import Paper.PrescribeQuery
import Paper.DeleteGrowth
import Paper.DeleteSizes

/-! # The explicit power inequality at each deletion -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay Williams.Components WilliamsSSE.Linear
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [DecidableEq J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}


omit [Fintype J] [DecidableEq J] in
theorem deletion_bound {t : I} (v : t ∈ transient (ints A)) (p : ℕ) (i j : Other t) :
    ((lastFactor A t * firstFactor A t)^(p+1)) i j ≤
    (A^p) i.val j.val + 2*(A^(p+1)) i.val j.val + (A^(p+2)) i.val j.val := by
  erw [drop_power v]
  apply (compare_product A t (A^p) i j).trans
  rw [Matrix.add_mul,Matrix.one_mul,← pow_succ',Matrix.mul_add,Matrix.mul_one,
    Matrix.add_mul,← pow_succ,← pow_succ]
  rw [show p+1+1=p+2 by omega]
  simp only [Matrix.add_apply]
  omega

omit [Fintype J] [DecidableEq J] in
theorem phase_power (A : Matrix I I ℕ) (o : I) (X : Matrix I J ℤ) :
    ∃ e ≤ Fintype.card I * Fintype.card I,
      early (A ^ PositiveDelay.period A o) X = ints A ^ e * X := by
  refine ⟨PositiveDelay.period A o * Fintype.card I,Nat.mul_le_mul_right _ (period_cap A o),?_⟩
  rw [early,ints_pow,pow_mul]

end WilliamsSSE.Paper.Prescription
end
