import Paper.ReadableSum

/-! # Changing bit positions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

theorem digit_shl (f n k : ℕ) :
    digit (2^n*f) k = if n ≤ k then digit f (k-n) else 0 := by
  unfold digit
  split
  next h =>
    rw [show 2^k=(2:ℕ)^n*2^(k-n) from by rw [← pow_add,Nat.add_sub_of_le h]]
    rw [Nat.mul_div_mul_left _ _ (by simp)]
  next h =>
    have g : k+1 ≤ n := by omega
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le g
    rw [e,pow_add,pow_succ,mul_assoc,mul_assoc,Nat.mul_div_cancel_left _ (by simp),Nat.mul_mod_right]

theorem Read.shl (p : Read Γ f) (q : Can Γ a) : Read Γ (fun x => 2^a x*f x) := by
  obtain ⟨k,c,e⟩ := p.width
  refine ⟨⟨_,q.add c,fun x => ?_⟩,?_⟩
  · rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (e x) (by simp)
  intro Y Δ v i r
  have h := q.pull v
  exact ((h.le r).ite (p.access v (r.sub h)) (.lit 0)).congr fun _ => (digit_shl ..).symm

theorem Can.twoPow (q : Can Γ a) : Read Γ (fun x => 2^a x) :=
  ((Read.lit 1).shl q).congr fun _ => mul_one _

theorem Read.shr (p : Read Γ f) (q : Can Γ a) : Read Γ (fun x => f x/2^a x) := by
  refine ⟨p.width.mono (fun _ => Nat.div_le_self ..),?_⟩
  intro Y Δ v i r
  exact (p.access v ((q.pull v).add r)).congr fun y => by
    simp only [digit,Nat.div_div_eq_div_mul,pow_add]

theorem low_digit (f n k : ℕ) :
    digit (f%2^n) k = if k<n then digit f k else 0 := by
  split
  next h =>
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n by omega)
    rw [e,pow_add,pow_succ]
    unfold digit
    rw [← Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
  next h =>
    exact digit_zero ((Nat.mod_lt f (by simp : 0<2^n)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Read.low (p : Read Γ f) (q : Can Γ a) : Read Γ (fun x => f x%2^a x) := by
  refine ⟨p.width.mono (fun _ => Nat.mod_le ..),?_⟩
  intro Y Δ v i r
  exact ((r.lt (q.pull v)).ite (p.access v r) (.lit 0)).congr fun _ => (low_digit ..).symm

end WilliamsSSE.Paper.Machine
end
