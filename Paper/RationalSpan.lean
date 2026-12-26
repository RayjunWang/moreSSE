import Paper.RationalClear

/-!
# The rationalized stationary group is the stable image
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix Module
open WilliamsSSE.Signed (Mat)
open scoped TensorProduct
variable {m n k : ℕ} {A : Mat m m} {B : Mat n n}

theorem vector_basis (v : RationalColumn m) :
    (∑ i, v i • rationalVector m (Pi.single i 1)) = v := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply,rationalVector]

theorem rationalMap_level (A : Mat m m) (q : ℚ) (v : Column m) :
    rationalMap A (q ⊗ₜ[ℤ] atLevel A 0 v) =
      projectStable A (q • rationalVector m v) := by
  rw [rationalMap,LinearMap.liftBaseChange_tmul,stable_level,stableAt_eval,
    slideBack_zero,map_smul]

theorem rationalMap_onto (A : Mat m m) : Function.Surjective (rationalMap A) := by
  rintro ⟨_,v,rfl⟩
  refine ⟨∑ i, v i ⊗ₜ[ℤ] atLevel A 0 (Pi.single i 1),?_⟩
  rw [map_sum]
  simp_rw [rationalMap_level]
  rw [← map_sum,vector_basis]
  rfl

def rationalEquiv (A : Mat m m) : ℚ ⊗[ℤ] D A ≃ₗ[ℚ] stableRange A :=
  LinearEquiv.ofBijective (rationalMap A) ⟨rationalMap_inj A,rationalMap_onto A⟩

theorem rational_tmul (A : Mat m m) (q : ℚ) (i : ℕ) (x : Column m) :
    rationalEquiv A (q ⊗ₜ[ℤ] atLevel A i x) =
      q • slideBack A i (projectStable A (rationalVector m x)) := by
  change rationalMap A _ = _
  rw [rationalMap,LinearMap.liftBaseChange_tmul,stable_level,stableAt_eval]

theorem rational_time (A : Mat m m) (v : ℚ ⊗[ℤ] D A) :
    rationalEquiv A ((time A).baseChange ℚ v) =
      (stableClock A).symm (rationalEquiv A v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul q z =>
    change rationalMap A _ = (stableClock A).symm (rationalMap A _)
    rw [LinearMap.baseChange_tmul,rationalMap,LinearMap.liftBaseChange_tmul,
      LinearMap.liftBaseChange_tmul,stable_time,map_smul]
  | add _ _ ih ik => rw [map_add,map_add,map_add,ih,ik,map_add]

end WilliamsSSE.Paper.Stationary
end
