import Paper.DetSchur

/-! # Coefficients of each factor need only integer matrix powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.IntegralDet
open Matrix Finset PowerSeries
variable {m n k j l t d N : ℕ}

def correction (A : Mat (n+1) (n+1)) : PS :=
  (base (rowBlock A) * geo (sectionMat A) * base (colBlock A)) 0 0

def scalar (A : Mat (n+1) (n+1)) : PS :=
  1 - X * C (tip A) - X * (X * correction A)

theorem next_det (A : Mat (n+1) (n+1)) :
    (form A).det = scalar A * (form (sectionMat A)).det := by
  rw [decompose,schur,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,neg_mul,neg_mul,mul_neg,neg_neg,mul_comm]
  simp [form,scalar,base,tip,finalIndex,correction]

def term (A : Mat (n+1) (n+1)) : ℕ → ℤ
  | 0 => 1
  | 1 => -tip A
  | t+2 => -(rowBlock A * sectionMat A^t * colBlock A) 0 0

theorem term_eq (A : Mat (n+1) (n+1)) (t : ℕ) :
    coeff t (scalar A) = term A t := by
  rw [scalar,map_sub,map_sub]
  match t with
  | 0 => simp [term]
  | 1 => rw [coeff_succ_X_mul,coeff_succ_X_mul];simp [term,coeff_one]
  | t+2 =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_X_mul]
    rw [coeff_C]
    simp [term,coeff_one,correction,product_coeff]

end WilliamsSSE.Paper.IntegralDet
end
