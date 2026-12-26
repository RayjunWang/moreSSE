import Paper.CentralProfile

/-! # The displayed polynomials are the actual characteristic polynomials -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable {g : Fin n → ℤ} {R : Type} [CommRing R]

theorem acted {v : Fin n → R} {z : R} (e : over R M *ᵥ v = z • v) (f : ℤ[X]) :
    over R (aeval M f) *ᵥ v = aeval z f • v := by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change (Int.castRingHom R).mapMatrix (a • (1 : ZMat n)) *ᵥ v = (a • (1 : R)) • v
    rw [map_zsmul,map_one,smul_mulVec,one_mulVec,smul_assoc,one_smul]
  | add u w h j =>
    rw [map_add,map_add,show over R (_+_) = over R (aeval M u) + over R (aeval M w) from
      map_add (Int.castRingHom R).mapMatrix _ _,add_mulVec,h,j,add_smul]
  | monomial i a ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,over_mul,← mulVec_mulVec,e,
      mulVec_smul,ih,map_mul (aeval z) _ X,aeval_X,mul_smul,smul_comm]

theorem companion_char (g : Fin n → ℤ) (s : 0 < n) :
    (companion g).charpoly = polynomial g := by
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_poly g s) (Matrix.charpoly_monic _) ?_ ?_
  · let K := AdjoinRoot (polynomial g)
    let z : K := AdjoinRoot.root (polynomial g)
    have e : Relation g z := by
      apply (eval_poly (R:=ℤ) z).mp
      rw [Algebra.algebraMap_self,Polynomial.map_id]
      exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    have a := acted (acts e) (companion g).charpoly
    rw [aeval_self_charpoly,show over K (0 : ZMat n)=0 from
      map_zero (Int.castRingHom K).mapMatrix,zero_mulVec] at a
    have u := congrFun a.symm ⟨0,s⟩
    rw [Pi.smul_apply,powerVec,pow_zero,smul_eq_mul,mul_one,Pi.zero_apply] at u
    exact AdjoinRoot.mk_eq_zero.mp ((AdjoinRoot.aeval_eq _).symm.trans u)
  · rw [charpoly_natDegree_eq_dim,Fintype.card_fin,degree_poly g s]

theorem Cyclic.char (c : Cyclic A g) (s : 0 < n) :
    (ints A).charpoly = polynomial g := by
  rw [← companion_char g s,← c.change,charpoly_mul_comm,← mul_assoc,c.right,one_mul]

end WilliamsSSE.Paper.Central
end
