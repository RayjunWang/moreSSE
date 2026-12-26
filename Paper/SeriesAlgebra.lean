import SSE
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! # The real power series algebra on a closed disk -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Series
open Williams Williams.Rounding Williams.Crossing Filter
open scoped Topology

variable {r b : ℝ} {f : Rounding.S}

theorem sum_iff (h : 0 ≤ r) : Summable (entry r f) ↔ Inside r f := by
  constructor
  · intro u
    refine ⟨∑' i, entry r f i,fun m => ?_⟩
    exact u.sum_le_tsum (Finset.range (m+1)) (fun i _ => entry_pos h f i)
  rintro ⟨b,u⟩
  exact summable_of_sum_range_le (entry_pos h f) (size_any h u)

theorem constant_size (r c : ℝ) : Size r |c| (PowerSeries.C c) := by
  intro n
  unfold Rounding.norm
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · simp [entry]
  intro a _ e
  simp [entry,PowerSeries.coeff_C,e]

/-- The carrier is exactly the series used by the crossing estimates. -/
def disk (h : 0 < r) : Subalgebra ℝ Rounding.S where
  carrier := { f | Inside r f }
  add_mem' := fun v w => Inside.add h.le v w
  mul_mem' := fun v w => Inside.mul h.le v w
  algebraMap_mem' := fun c => ⟨|c|,constant_size r c⟩

theorem member (h : 0 < r) (f : Rounding.S) :
    f ∈ disk h ↔ Summable (fun i => |PowerSeries.coeff i f| * r^i) :=
  (sum_iff h.le).symm

abbrev Sequence := lp (fun _ : ℕ => ℝ) 1

theorem scaled_one (x : Sequence) :
    HasSum (fun i => ‖x i‖) ‖x‖ := by
  simpa using lp.hasSum_norm (p:=1) (by simp) x

theorem scaled_mem (h : 0 < r) (x : disk h) : Memℓp (part r (x:Rounding.S)) 1 := by
  apply memℓp_gen
  simpa using Inside.absolutely h.le le_rfl (show Inside r (x:Rounding.S) from x.property)

end WilliamsSSE.Paper.Series
end
