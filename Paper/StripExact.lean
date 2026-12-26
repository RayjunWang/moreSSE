import Paper.StripPush
import Paper.StripSegment

/-! # Exact correspondence between strip diagrams and fixed-length words -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Diagram

variable [DecidableEq I] (P : Mat r m) (Q : Mat m r) (D : Diagram I (Q*P) B k)

theorem upper_power (j : ℕ) :
    (push P Q D).R^(j+1) =
      fromBlocks 0 (P * inc D.left * D.R^j) 0 (D.R^(j+1)) := by
  induction j with
  | zero =>
    rw [pow_one,pow_zero,pow_one,Matrix.mul_one]
    rfl
  | succ j ih =>
    rw [pow_succ,ih]
    change _ * fromBlocks 0 (P*inc D.left) 0 D.R = _
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,Matrix.mul_assoc,pow_succ]

theorem lower_power (j : ℕ) :
    (push P Q D).S^(j+1) =
      fromBlocks 0 0 (D.S^j * ((inc D.left)ᵀ * Q)) (D.S^(j+1)) := by
  induction j with
  | zero =>
    rw [pow_one,pow_zero,pow_one,Matrix.one_mul]
    rfl
  | succ j ih =>
    rw [pow_succ',ih]
    change fromBlocks 0 0 ((inc D.left)ᵀ*Q) D.S * _ = _
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_assoc,pow_succ']

theorem front_push : (push P Q D).front = P*D.front := by
  rw [front,upper_power,select]
  rw [front,← Matrix.mul_assoc P _ (inc D.right)ᵀ,← Matrix.mul_assoc P, mul_inc]
  rfl

theorem rear_push : (push P Q D).rear = D.rear * Q := by
  rw [rear,lower_power,select]
  rw [rear,Matrix.mul_assoc,Matrix.mul_assoc,inc_mul]
  rfl

end Diagram

/-- At length zero we require one common numbering on both boundaries. -/
theorem diagrams (p : Products A B k U V) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (D : Diagram I A B k),
      D.front = U ∧ D.rear = V := by
  induction p with
  | @nil m T =>
    refine ⟨Fin m,inferInstance,inferInstance,Diagram.empty T,?_⟩
    simp [Diagram.front,Diagram.rear,Diagram.empty,inc_id]
  | @cons a b c j P Q T X Y w ih =>
    obtain ⟨I,fi,di,D,p,q⟩ := ih
    refine ⟨Fin a ⊕ I,inferInstance,inferInstance,Diagram.push P Q D,?_⟩
    rw [Diagram.front_push,Diagram.rear_push,p,q]
    exact ⟨rfl,rfl⟩

end WilliamsSSE.Paper.Strip
end
