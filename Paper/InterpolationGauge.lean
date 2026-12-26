import Paper.InterpolationPeak

/-! # Unbalanced path with uniform estimates on the difference from the base -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Interpolation
open Williams Williams.Rounding Williams.Crossing Matrix PowerSeries Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I]
  {k d n : ℕ} {r a b h R e u u₁ u₂ z τ s : ℝ}
local notation "M" => Matrix I I Rounding.S
local notation "G" => (Matrix I I Rounding.S)ˣ
local notation "PM" => Matrix I I (Polynomial ℝ)
local notation "J" => Set.Icc (0 : ℝ) 1
local notation "V" => I → ℝ
local notation "W" => I → Rounding.S
local notation "dim" => (Fintype.card I : ℝ)
variable {H₀ H₁ H D Z : Matrix I I Rounding.S} {v₀ v₁ v l : I → Rounding.S} {x₀ x₁ : I → ℝ} {c : Rounding.S}


theorem corrected (j : I)
    (p : EndpointData r R e u τ k l H₀ x₀ v₀)
    (q : EndpointData r R e u τ k l H₁ x₁ v₁)
    (m : (endpoint H₀ x₀ v₀).det = (endpoint H₁ x₁ v₁).det)
    (data : RangeData h r R (τ*e) b k (start l) Z c (endpoint H₀ x₀ v₀).det)
    (safety : Margins (Fintype.card I) τ e b u u₁ u₂ z) :
    ∃ (A U L : ℝ → M) (X : ℝ → I → ℝ) (y : ℝ → I → S),
      OnePole h r R A U L X y c ∧ Transport.Bright X ∧
      X 0 = x₀ ∧ X 1 = x₁ ∧ X = straight x₀ x₁ ∧
      A 0 = endpoint H₀ x₀ v₀ ∧ A 1 = endpoint H₁ x₁ v₁ ∧
      ∀ s ∈ J, Vanish k (A s-start l) ∧ Peak r z (A s) ∧
          Peak r (τ * (u₁ + (τ*e+τ*e))) (A s-start l) ∧ High r k u₂ (A s) := by
  have hR := ((data.hh.trans data.order).trans data.large).le
  have a := p.balance hR safety.pos₁ safety.before
  have b' := q.balance hR safety.pos₁ safety.before
  have eq := compressed_det p.column H₀ v₀
  have e₁ := eq.trans (m.trans (compressed_det q.column H₁ v₁).symm)
  rw [← eq] at data
  obtain ⟨Y,U,L,y,corr,f,g,w⟩ := interpolate_strict j a b' e₁ data
  let X := straight x₀ x₁
  have t (s : ℝ) (hs : s ∈ J) : Ratio τ (X s) := straight_ratio p.column q.column hs
  have real := corr.from_balanced (straight_cont x₀ x₁) t
  refine ⟨_,_,_,_,_,real,fun s hs => (t s hs).pos,straight_first _ _,straight_last _ _,rfl,?_,?_,?_⟩
  · rw [straight_first,f,compressed_eq p.column,gauge_return p.column]
  · rw [straight_last,g,compressed_eq q.column,gauge_return q.column]
  intro s hs
  obtain ⟨low,peak,highPeak,hi⟩ := w s hs
  refine ⟨gauge_low (t s hs) low,(gauge_peak (t s hs) peak).relax safety.peak,?_,
    gauge_high (t s hs) hi safety.pos₂ safety.after⟩

  have m := gauge_peak (t s hs) highPeak
  rw [gauge_sub,gauge_base (t s hs)] at m
  apply m.relax
  have after := safety.after
  have nonneg := mul_nonneg p.column.nonneg safety.pos₂
  exact mul_le_mul_of_nonneg_left (add_le_add_left (by linarith) _) p.column.nonneg

end WilliamsSSE.Paper.Interpolation
end
