import Paper.RegisterMinor

/-! # Bounded addresses for coefficients of all leading blocks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset IntegralDet
variable {m k : X → ℕ} {A : ∀ x, Board (n x)}

def front {r : ℕ} (B : Board r) (m : ℕ) (i : Fin (r+1)) :=
  if t : m ≤ r then coefficients r m (leading B t) i else 0

section
variable {r l w : ℕ} (B : Board r) (i : Fin (r+1))

theorem front_zero : front B 0 i = if i.val=0 then 1 else 0 := by
  rw [front,dif_pos (Nat.zero_le _),coefficients_zero]

theorem front_last : front B r i = coefficients r r B i := by
  rw [front,dif_pos le_rfl]
  rfl

theorem front_next (t : l+1 ≤ r) :
    front B (l+1) i = ∑ j ∈ range (i.val+1), item (leading B t) j*front B l (before i j) := by
  rw [front,dif_pos t,coefficients_succ,convolve,keep_eq,keep_eq]
  refine sum_congr rfl ?_
  intro j d
  rw [front,dif_pos (show l ≤ r from by omega)]
  simp only [restrictTo,min_eq_left (Nat.le_of_lt_succ (mem_range.mp d))]
  rfl

theorem front_step (e : 0<l) (t : l-1+1 ≤ r) :
    front B l i = ∑ j ∈ range (i.val+1), item (leading B t) j*front B (l-1) (before i j) :=
  (congrArg (fun k => front B k i) (Nat.sub_add_cancel e).symm).trans (front_next B i t)

theorem front_bound (u : Pivot.Small w B) (t : l ≤ r) :
    (front B l i).natAbs < 2^(coeffBits r r w r+1) := by
  rw [front,dif_pos t]
  have z : Pivot.Small w (leading B t) := u.sub _ _
  refine (coeff_size z t i).trans_lt (Nat.pow_lt_pow_right (by decide) ?_)
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ t)

end

theorem Can.coeffWidth (p : Can Γ n) (q : Can Γ k) :
    Can Γ (fun x => coeffBits (n x) (n x) (k x) (n x)+1) := by
  have w := p.add ((p.add (q.add ((p.add q).mul p))).add q)
  exact ((((p.add (.lit 1)).add w).mul p).add (.lit 1))

end WilliamsSSE.Paper.Machine
end
