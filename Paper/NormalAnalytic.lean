import Paper.NormalWindow
import Paper.SeriesDisk

/-! # A common error bound and disk of analyticity before and after phase choices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h r R u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}

variable {K : Type} [Fintype K] {pr : Parameters t q m N l j h ν R₀ ρ}

structure TailEstimates (T : ℕ) (d : ℝ) (hr : 0 < r) (k : ℕ)
    (H : Matrix K K Rounding.S) (x y : K → ℝ) : Prop where
  left : ∀ i, 0 < x i ∧ within T d (x i)
  right : ∀ i, 0 < y i ∧ within T d (y i)
  coefficients : ∀ i j m, k ≤ m → within T (d^2) (part r (H i j) m)
  order : Vanish k (H - poleTerm r k x y)
  remainder : ∃ E : Matrix K K (Series.disk hr),
    Series.forget E = H - poleTerm r k x y ∧ Series.rowNorm E ≤ uniformLoss T * d^2
  analytic : ∀ i j, AnalyticOnNhd ℂ (Series.evaluate ((H - poleTerm r k x y) i j))
    (Metric.closedBall 0 r)

theorem Chosen.leading_bound (a : Chosen T pr) (hs : 0 < h) (vs : 0 < ν)
    {x : ℝ} (w : pr.s.val 1 (-120) ≤ x ∧ x ≤ pr.s.val 1 20) :
    0 < x ∧ within T (factorBase T ν h) x := by
  have g := Chosen.window a hs vs 1 (i := -120) (topIndex := 20) (x:=x) (by decide) (by decide) w
  rw [pow_one] at g
  exact ⟨(pr.s.pos 1 (-120)).trans_le w.1,g⟩

theorem Chosen.tail (a : Chosen T pr) (hs : 0 < h) (vs : 0 < ν)
    {H : Matrix K K Rounding.S} {x y : K → ℝ}
    (w : HighPart pr.s pr.r pr.R k H x y) :
    TailEstimates T (factorBase T ν h) pr.rad.positive k H x y := by
  obtain ⟨⟨E,e,c⟩,v⟩ := Series.analytic_matrix w.norm pr.rad.positive pr.rad.order
  refine ⟨?_,?_,?_,w.order,⟨E,e,c.trans (a.upper_bound hs vs (i:=55) 2 (by decide))⟩,v⟩
  · exact fun i => a.leading_bound hs vs (x:=x i) (w.left i)
  · exact fun i => a.leading_bound hs vs (x:=y i) (w.right i)
  intro i j m hi
  exact a.window hs vs 2 (i := -300) (topIndex := 20) (x:=part pr.r (H i j) m) (by decide) (by decide) (w.weights i j m hi)

end WilliamsSSE.Paper.Normalization
end
