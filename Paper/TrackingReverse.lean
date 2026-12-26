import Paper.TrackingGrid

/-! # Continuity of the inverse path in the coefficient norm -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Tracking
open Williams Williams.Rounding Williams.Rounding.Numerical Filter
variable {I : Type} [Fintype I] [DecidableEq I] {r d e a δ : ℝ} {m k : ℕ}
  {F H : ℝ → (Matrix I I Rounding.S)ˣ} {X Y : (Matrix I I Rounding.S)ˣ}
  {t : ℕ → ℝ}
local notation "J" => Set.Icc (0:ℝ) 1
local notation "G" => (Matrix I I Rounding.S)ˣ

theorem reverse (hr : 0 ≤ r) (h : WeightedPath r k H Y) :
    WeightedPath r k (fun s => (H s)⁻¹) Y⁻¹ := by
  obtain ⟨d,hd,w⟩ := h.bounded hr
  refine ⟨by rw [h.first,inv_one], by rw [h.last], fun s hs => ⟨d,(w s hs).inv⟩,?_⟩
  intro s hs ε hε
  have dp : 0 < d := zero_lt_one.trans_le hd
  obtain ⟨δ,hδ,g⟩ := h.cont s hs (ε/d/d) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro u hu huu
  have j := (g u hu huu).inv_diff hr (w u hu).back (w s hs).back
  rwa [mul_div_cancel₀ _ dp.ne',div_mul_cancel₀ _ dp.ne'] at j

theorem strand (hr : 0 ≤ r) (h : WeightedPath r k F X)
    (hd : 1 ≤ d) (g : ∀ s ∈ J, InDisk r k d (F s)) (ha : 0 < a) :
    ∃ δ > 0, ∀ m t, Partition m t → Fine m t δ →
      Strand r k d a m (fun i => F (t i)) := by
  have dp : 0 < d := zero_lt_one.trans_le hd
  have b : 0 < a/d/d := by positivity
  have le : a/d/d ≤ a := (div_le_self (by positivity) hd).trans (div_le_self ha.le hd)
  obtain ⟨δ,hδ,hg⟩ := h.uniform hr b
  refine ⟨δ,hδ,?_⟩
  intro m t p f
  have v (i : ℕ) (hi : i ≤ m) := g _ (p.unit i hi)
  have w (i : ℕ) (hi : i < m) := hg _ (p.unit i hi.le) _ (p.unit _ hi) (f i hi)
  refine ⟨v,fun i hi => (w i hi).relax le,?_⟩
  intro i hi
  have e := (w i hi).inv_diff hr (v _ hi).back (v _ hi.le).back
  rwa [mul_div_cancel₀ _ dp.ne',div_mul_cancel₀ _ dp.ne'] at e

end WilliamsSSE.Paper.Tracking
end
