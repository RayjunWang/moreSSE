import Paper.NormalAnalytic

/-! # The low diagonal has an inverse in the stated Banach algebra -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h r R u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}

variable {K : Type} [Fintype K] [DecidableEq K]
    {pr : Parameters t q m N l j h ν R₀ ρ}

def LowEstimate (T : ℕ) (hr : 0 < r) (v : K → Rounding.S) : Prop :=
  ∃ Z : Matrix K K (Series.disk hr), Series.rowNorm Z ≤ uniformLoss T ∧
    (1 - Matrix.diagonal v) * Series.forget Z = 1 ∧
    Series.forget Z * (1 - Matrix.diagonal v) = 1

theorem Chosen.inverse (a : Chosen T pr) (hs : 0 < h) (vs : 0 < ν)
    {v : K → Rounding.S} (w : LowPart pr.s pr.R k v) :
    LowEstimate T pr.rad.positive v := by
  obtain ⟨Z,u,z⟩ := w.inverse
  obtain ⟨Y,e,l⟩ := Series.smaller pr.rad.positive pr.rad.order.le u
  have f : pr.s.val 0 200 ≤ uniformLoss T := by
    simpa only [pow_zero,mul_one] using a.upper_bound hs vs (i:=200) 0 (by decide)
  rw [← e] at z
  exact ⟨Y,l.trans f,z,mul_eq_one_comm.mp z⟩

end WilliamsSSE.Paper.Normalization
end
