import Paper.RationalLimit

/-!
# Clearing the denominator of a rational tensor without choosing coordinates
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix Module
open WilliamsSSE.Signed (Mat)
open scoped TensorProduct
variable {m n k : ℕ} {A : Mat m m} {B : Mat n n}

theorem rational_clear {V : Type} [AddCommGroup V]
    (x : ℚ ⊗[ℤ] V) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : V, d • x = (1 : ℚ) ⊗ₜ[ℤ] z := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1,by decide,0,by simp⟩
  | tmul q v =>
    refine ⟨q.den,q.den_pos,q.num • v,?_⟩
    rw [TensorProduct.smul_tmul',nsmul_eq_mul,Rat.den_mul_eq_num,
      TensorProduct.tmul_smul (R := ℤ) q.num (1 : ℚ) v,TensorProduct.smul_tmul',zsmul_eq_mul,mul_one]
  | add x y hx hy =>
    obtain ⟨d,hd,v,hv⟩ := hx
    obtain ⟨f,hf,w,hw⟩ := hy
    refine ⟨d*f,Nat.mul_pos hd hf,f • v + d • w,?_⟩
    rw [smul_add,TensorProduct.tmul_add,TensorProduct.tmul_smul,
      TensorProduct.tmul_smul,← hv,← hw,← mul_smul,← mul_smul,Nat.mul_comm f d]

def rationalMap (A : Mat m m) : ℚ ⊗[ℤ] D A →ₗ[ℚ] stableRange A :=
  (stableEmbedding A).liftBaseChange ℚ

theorem rationalMap_inj (A : Mat m m) : Function.Injective (rationalMap A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨d,hd,z,e⟩ := rational_clear x
  have h := congrArg (rationalMap A) e
  rw [map_nsmul,hx,smul_zero,rationalMap,LinearMap.liftBaseChange_one_tmul] at h
  have hz := stable_inj A (h.symm.trans (map_zero _).symm)
  rw [hz,TensorProduct.tmul_zero,← Nat.cast_smul_eq_nsmul ℚ] at e
  exact (smul_eq_zero.mp e).resolve_left (by exact_mod_cast hd.ne')

end WilliamsSSE.Paper.Stationary
end
