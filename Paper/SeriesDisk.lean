import Paper.SeriesTruncations
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Basic

/-! # Analytic extension of a real series to a neighborhood of a complex disk -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Series
open Williams Williams.Rounding Williams.Crossing Filter
open scoped Topology

variable {r b : ℝ} {f : Rounding.S}

open FormalMultilinearSeries
open scoped NNReal
variable {R : ℝ}

def coefficients (f : Rounding.S) (n : ℕ) : ℂ := (PowerSeries.coeff n f : ℝ)

def evaluate (f : Rounding.S) (z : ℂ) := ∑' n, coefficients f n * z^n

theorem radius (u : Inside R f) (h : 0 ≤ R) :
    ENNReal.ofReal R ≤ (ofScalars ℂ (coefficients f)).radius := by
  let R' : ℝ≥0 := ⟨R,h⟩
  have s : Summable (fun n => ‖ofScalars ℂ (coefficients f) n‖ * (R':ℝ)^n) := by
    simp only [ofScalars_norm,coefficients,Complex.norm_real,Real.norm_eq_abs]
    exact (sum_iff h).mpr u
  rw [ENNReal.ofReal_eq_coe_nnreal h]
  exact (ofScalars ℂ (coefficients f)).le_radius_of_summable (r:=R') s

theorem analytic_disk (u : Inside R f) (h : 0 ≤ r) (v : r < R) :
    AnalyticOnNhd ℂ (evaluate f) (Metric.closedBall 0 r) := by
  have eqn : evaluate f = (ofScalars ℂ (coefficients f)).sum := by
    funext z
    exact (ofScalars_sum_eq (coefficients f) z).symm
  rw [eqn]
  intro z hz
  apply (ofScalars ℂ (coefficients f)).analyticOnNhd z
  rw [Metric.mem_eball,edist_dist]
  have l : 0 ≤ R := h.trans v.le
  apply lt_of_lt_of_le _ (radius u l)
  exact (ENNReal.ofReal_lt_ofReal_iff (h.trans_lt v)).mpr
    ((Metric.mem_closedBall.mp hz).trans_lt v)

theorem analytic_matrix {I : Type} [Fintype I] {A : Matrix I I Rounding.S}
    (u : Bound R b A) (h : 0 < r) (v : r < R) :
    (∃ B : Matrix I I (disk h), forget B = A ∧ rowNorm B ≤ b) ∧
      ∀ i j, AnalyticOnNhd ℂ (evaluate (A i j)) (Metric.closedBall 0 r) :=
  ⟨smaller h v.le u,fun i j => analytic_disk ⟨b,u.size (h.trans v).le i j⟩ h.le v⟩

end WilliamsSSE.Paper.Series
end
