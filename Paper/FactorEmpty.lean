import Paper.FactorEuler

/-! # The zero label has the identity correction -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Layer Symbols
open Williams.Congruence Matrix
variable {N : ℕ}

theorem code_zero (N : ℕ) : code (0 : SG.Vector N) = 0 := by
  have h := polynomial_code (0 : SG.Vector N)
  simp at h
  exact h

theorem clip_same (p : Z) (h : p.natDegree ≤ N) : clip N p = p := by
  ext i
  rw [clip_coeff]
  split
  · rfl
  exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem zero_x (N : ℕ) : x (0 : SG.Vector N) = 0 := by
  rw [x,code_zero,clip_same _ (by simp)]

theorem zero_r (N : ℕ) : invF (0 : SG.Vector N) = 1 := by
  rw [invF,zero_x,geometric,zero_mul,zero_mul,add_zero,clip_same _ (by simp)]

theorem zero_start (h : 0 < N) : start (0 : SG.Vector N) = 1 := by
  rw [start,p,q,zero_x,zero_r,mul_one,mul_one,clip_same X (by rw [natDegree_X];exact h),
    clip_same 0 (by simp)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [east,south,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply,Matrix.one_apply]

theorem zero_torus (N : ℕ) : torus (0 : SG.Vector N) = 1 := by
  rw [torus,f,zero_x,zero_r,zero_mul,sub_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [east,south,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply,Matrix.one_apply]

theorem zero_pair (h : 0 < N) : pair (0 : SG.Vector N) = 1 := by
  rw [pair,zero_start h,zero_torus,one_mul]

theorem zero_triple (h : 0 < N) : triple (0 : SG.Vector N) = 1 := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp [triple,left,zero_pair h,Matrix.one_apply]
  · fin_cases i <;> simp [triple,left,arm,zero_pair h,Matrix.one_apply]
  · simp [triple,left]
  · simp [triple,left]

end WilliamsSSE.Paper.Factorial
end
