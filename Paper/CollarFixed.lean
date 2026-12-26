import Paper.CollarGate

/-! # The projection fixes the next row after the preceding rows are folded -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Collar
open Williams WilliamsSSE.Delay WilliamsSSE.Calm WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {H d N : ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
variable {E F : Block I} {p : ℤ → Block I} {x y z : ℤ}

def altered (H : ℕ) (p : ℤ → Block I) (x y : ℤ) (E : Block I) :=
  form H p+clip H (mark x y E)

theorem combine (z : ℤ) :
    gate H F (· < z)*gate H F (· = z)=gate H F (· < z+1) := by
  rw [gate,gate,gate,diagonal_mul_diagonal]
  congr 1
  funext r
  split_ifs <;> first | omega | simp

theorem unchanged (π : Projection F) (e : F*E=E)
    (b : ∀ s, s ≤ y → p s=0) (h : z ≤ y) :
    gate H F (· = z) * (altered H p x y E * gate H F (· < z)) =
      altered H p x y E * gate H F (· < z) := by
  apply Matrix.ext
  intro i j
  rw [gate,diagonal_mul,gate,mul_diagonal]
  split
  next a =>
    have w : p i.val=0 := b _ (a.le.trans h)
    have g : altered H p x y E i j =
        (if i.val=j.val+1 then 1 else 0) + (if i.val=x ∧ j.val=y then E else 0) := by
      simp [altered,form,down,clip,bank,w,mark]
    rw [g,Matrix.add_mul,Matrix.mul_add]
    congr 1
    · split
      next r =>
        rw [if_pos (show j.val<z by omega),one_mul,π.square]
      rw [zero_mul,mul_zero]
    · split
      · split
        · rw [← Matrix.mul_assoc,e]
        rw [← Matrix.mul_assoc,e]
      rw [zero_mul,mul_zero]
  rw [one_mul]

theorem cleared (e : E*F=0) :
    altered H p x y E * gate H F (· < y+1)=form H p * gate H F (· < y+1) := by
  apply Matrix.ext
  intro i j
  rw [gate,mul_diagonal,mul_diagonal,altered,Matrix.add_apply,Matrix.add_mul,clip,of_apply,mark]
  split_ifs <;> first | omega | simp [e]


end WilliamsSSE.Paper.Collar
end
