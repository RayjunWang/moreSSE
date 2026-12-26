import Paper.ReadableProduct
import Paper.Division

/-! # Obtaining long division from a product and a correction -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

open Space.Division

theorem Read.levels (v : Read Γ a) : Can Γ (fun x => Machine.levels (a x)) := by
  obtain ⟨b,c,r⟩ := v.width
  refine (c.add (.lit 1)).least (S:=fun x i => a x < 2^i) ?_
    (fun x => Nat.lt_succ_of_le (level_iff.mpr (r x))) (fun _ => level_low _)
    fun _ _ e => level_iff.mpr e
  intro Y Δ w i k _
  exact (v.pull w).lt k.twoPow

theorem Read.log (v : Read Γ a) (p : ∀ x, 0<a x) :
    Can Γ (fun x => Nat.log 2 (a x)+1) := by
  refine v.levels.congr fun x => ?_
  exact le_antisymm (level_iff.mpr (Nat.lt_pow_succ_log_self (by decide) _))
    (Nat.log_lt_of_lt_pow (p x).ne' (level_low _))

theorem calc_num (x z l : ℕ) :
    (∏ i ∈ range l, (x^(2^i)+z^(2^i))) = numerator x z l := by
  induction l with
  | zero => simp [numerator]
  | succ l ih => rw [prod_range_succ,numerator,ih]

theorem Read.trial (p : Read Γ f) (r : Can Γ a) (s : Read Γ g)
    (q : Can Γ b) (t : Can Γ (fun x => 2^b x)) :
    Read Γ (fun x => Space.Division.trial (f x) (2^a x) (g x) (b x)) := by
  have h : Stream Γ b (fun x i => (2^a x)^(2^i)+g x^(2^i)) := by
    intro Y Δ v i k d
    have m := (Can.lit 2).pow k ((t.pull v).bound.mono fun y =>
      Nat.pow_le_pow_right (by decide) (d y).le)
    exact ((r.twoPow.pull v).pow m).add ((s.pull v).pow m)
  refine ((p.mul (h.product q)).shr (r.mul t)).congr fun x => ?_
  simp only [Space.Division.trial,calc_num,pow_mul]

theorem Read.divide (p : Read Γ f) (s : Read Γ g) (e : ∀ x, 0 < g x) :
    Read Γ (fun x => f x/g x) := by
  obtain ⟨b,c,t⟩ := p.width
  have y := s.log e
  have r := c.add (.lit 1)
  have k := p.trial y (y.twoPow.sub s) r.levels r.upper
  have q := k.add (.lit 1)
  refine (Read.ite ((q.mul s).le p) q k).congr fun x => ?_
  exact divide_eq (e x) (t x)

theorem Read.div (p : Read Γ f) (q : Read Γ g) : Read Γ (fun x => f x/g x) := by
  apply (q.eq (.lit 0)).read_branch
  · exact (Read.lit 0).congr fun y => by rw [y.property,Nat.div_zero]
  · let w := Query.incl Γ fun x => g x ≠ 0
    exact (p.pull w).divide (q.pull w) fun y => Nat.pos_of_ne_zero y.property

theorem Read.mod (p : Read Γ f) (q : Read Γ g) : Read Γ (fun x => f x%g x) :=
  (p.sub (q.mul (p.div q))).congr fun x => by
    have := Nat.mod_add_div (f x) (g x)
    omega

end WilliamsSSE.Paper.Machine
end
