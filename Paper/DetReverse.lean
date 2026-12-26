import Paper.DetSeries

/-! # The last coefficient gives the determinant with its usual sign -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.IntegralDet
open Matrix Finset PowerSeries
variable {m n k j l t d N : ℕ}

theorem reverse_series (A : Mat n n) : (A.charpolyRev : PS) = (form A).det := by
  let e : Polynomial ℤ →+* PS := Polynomial.coeToPowerSeries.ringHom
  change e A.charpolyRev = _
  rw [Matrix.charpolyRev,RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change e ((1 - (Polynomial.X:Polynomial ℤ) • A.map Polynomial.C) i j) = form A i j
  rw [Matrix.sub_apply,map_sub,Matrix.smul_apply,smul_eq_mul,map_mul,Matrix.map_apply,
    form,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,base,Matrix.map_apply]
  simp only [e,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,Polynomial.coe_X,
    Matrix.one_apply]
  split <;> simp

theorem recover (A : Mat n n) :
    (-1:ℤ)^n * coeff n (form A).det = A.det := by
  rw [← reverse_series,Polynomial.coeff_coe,← Matrix.reverse_charpoly,Polynomial.coeff_reverse,
    Matrix.det_eq_sign_charpoly_coeff]
  simp [Matrix.charpoly_natDegree_eq_dim]

end WilliamsSSE.Paper.IntegralDet
end
