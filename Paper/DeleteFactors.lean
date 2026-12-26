import Paper.OrbitExtent
import SSE

/-! # Uniform one-step domination for any transient vertex -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}
variable {a b c d r s : ℕ} {t : I}

theorem factor_right (A : Matrix I I ℕ) (t i : I) (z : Other t) :
    firstFactor A t i z ≤ (1+A) i z.val := by
  simp only [firstFactor,natural,map_apply,firstCut,of_apply,ints_apply,
    Matrix.add_apply,Matrix.one_apply]
  split_ifs <;> omega

theorem factor_left (A : Matrix I I ℕ) (t i : I) (z : Other t) :
    lastFactor A t z i ≤ (1+A) z.val i := by
  simp only [lastFactor,natural,map_apply,lastCut,of_apply,ints_apply,
    Matrix.add_apply,Matrix.one_apply]
  split_ifs <;> omega

theorem right_compare (A : Matrix I I ℕ) (t : I) (T : Matrix I I ℕ) (i : I) (z : Other t) :
    (T * firstFactor A t) i z ≤ (T * (1+A)) i z.val := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (factor_right A t j z))

theorem compare_product (A : Matrix I I ℕ) (t : I) (T : Matrix I I ℕ) (i j : Other t) :
    (lastFactor A t * T * firstFactor A t) i j ≤ ((1+A) * T * (1+A)) i.val j.val := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc (1+A),Matrix.mul_apply,Matrix.mul_apply]
  exact Finset.sum_le_sum (fun z _ => Nat.mul_le_mul (factor_left A t z i) (right_compare A t T z j))

end WilliamsSSE.Paper.Prescription
