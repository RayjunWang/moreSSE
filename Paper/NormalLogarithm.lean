import Paper.NormalAll
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The logarithmic formulation of the uniform losses in Proposition 6.1 -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h r R u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}

/-- Every fixed power of the budget gives one of the permitted
exp(o(H)) bounds, with H = T^5+1. -/
theorem log_limit (d : ℕ) :
    Tendsto (fun T : ℕ => Real.log (budget T ^ d) / (Timing.length T + 1 : ℕ))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  have p : 1 < Real.exp (ε/2) := Real.one_lt_exp_iff.mpr (by positivity)
  filter_upwards [subexponential d _ p,large_budget 1] with T u v
  have a : 1 ≤ budget T ^ d := one_le_pow₀ v
  have b := Real.log_le_log (zero_lt_one.trans_le a) u
  rw [Real.log_pow (Real.exp _),Real.log_exp] at b
  have z : 0 < ((Timing.length T + 1 : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Real.log_nonneg a) z.le)]
  apply lt_of_le_of_lt _ (half_lt_self e)
  apply (div_le_iff₀ z).mpr
  rw [mul_comm]
  exact b

end WilliamsSSE.Paper.Normalization
end
