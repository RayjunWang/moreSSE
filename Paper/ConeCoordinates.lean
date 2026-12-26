import Paper.ConeLimit

/-!
# Testing an arbitrary integral linear functional on the normalized columns
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Williams.PositiveDelay Matrix Filter Topology
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Perron (realM realM_pow Both other)
variable {m n : ℕ} {A : Mat m m} {B : Mat n n} {r s : ℝ}
  {x y : Fin m → ℝ} {u v : Fin n → ℝ}

def samples (F : D A →ₗ[ℤ] ℝ) (i : Fin m) : ℝ :=
  F (atLevel A 0 (Pi.single i 1))

theorem evaluate_samples (F : D A →ₗ[ℤ] ℝ) (a : Column m) :
    F (atLevel A 0 a) = samples F ⬝ᵥ toReal a := by
  have e : ∑ i : Fin m, a i • (Pi.single i 1 : Column m) = a := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← e,map_sum,map_sum]
  unfold dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul,map_smul,zsmul_eq_mul,mul_comm]
  rfl

theorem PerronPair.linear_limit (h : PerronPair A r x y) (F : D A →ₗ[ℤ] ℝ) (a : Column m) :
    Tendsto (fun k : ℕ => r⁻¹^k * F (atLevel A 0 (ints (A^k) *ᵥ a))) atTop
      (𝓝 ((samples F ⬝ᵥ x) * dot y a)) := by
  have p := tendsto_finsetSum Finset.univ fun i _ =>
    (h.column_limit a i).const_mul (samples F i)
  have e (k : ℕ) : r⁻¹^k * F (atLevel A 0 (ints (A^k) *ᵥ a)) =
      ∑ i, samples F i * (r⁻¹^k * toReal (ints (A^k) *ᵥ a) i) := by
    rw [evaluate_samples,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  simp only [dotProduct,Finset.sum_mul,mul_assoc,e]
  exact p

end WilliamsSSE.Paper.Stationary
end
