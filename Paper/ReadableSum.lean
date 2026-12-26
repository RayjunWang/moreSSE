import Paper.ReadableFamily

/-! # Computing a bit of an implicit sum -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

theorem Stream.column (p : Can Γ a) (h : Stream Γ a u) (j : Can Γ i) :
    Can Γ fun x => Machine.column (a x) (u x) (i x) :=
  p.sum (u:=fun x k => digit (u x k) (i x)) fun v _ c t => (h v c t).get (j.pull v)

theorem Stream.carry (p : Can Γ a) (h : Stream Γ a u) (j : Can Γ i) :
    Can Γ fun x => Machine.carry (a x) (u x) (i x) := by
  refine j.fold (u:=fun x t => Machine.carry (a x) (u x) t)
    ((Can.lit 0).congr fun _ => by simp [Machine.carry,tails,Nat.mod_one])
    ⟨_,p.bound,fun _ _ _ => carry_bound ..⟩ ?_
  intro Y Δ v l c _ r
  have q := Stream.column (u:=fun y => u (v y)) (p.pull v) (h.pull v) c
  exact ((r.add q).div (.lit 2)).congr fun _ => (next_carry ..).symm

theorem Stream.sum (p : Can Γ a) (h : Stream Γ a u) :
    Read Γ fun x => ∑ j ∈ range (a x), u x j := by
  obtain ⟨b,c,t⟩ := h.limit p
  refine ⟨⟨_,p.add c,fun x => ?_⟩,?_⟩
  · rw [pow_add]
    calc
      _ ≤ ∑ _j ∈ range (a x), 2^b x := sum_le_sum fun j y =>
        (t x j (mem_range.mp y)).le
      _ = a x * 2^b x := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by simp)
  intro Y Δ v i r
  have o := Stream.carry (u:=fun y => u (v y)) (p.pull v) (h.pull v) r
  have n := Stream.column (u:=fun y => u (v y)) (p.pull v) (h.pull v) r
  exact ((o.add n).mod (.lit 2)).congr fun _ => (sum_digit ..).symm

theorem Read.add (h : Read Γ f) (k : Read Γ g) : Read Γ (fun x => f x+g x) := by
  let v (x : X) (i : ℕ) := if i=0 then f x else g x
  have t : Stream Γ (fun _ => 2) v := by
    intro Y Δ p a r _
    exact Read.ite r.zero (h.pull p) (k.pull p)
  exact (t.sum (.lit 2)).congr fun _ => by simp [sum_range_succ,v]

end WilliamsSSE.Paper.Machine
end
