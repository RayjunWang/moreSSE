import Paper.InterpolationDegree

/-! # Selecting the two moving vectors for the polynomial lifting lemma -/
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


variable {p q : Bridge.Board I} {z₀ : Bridge.Z}
  {t : Bridge.Calibration k p q z₀ h}
  {E F : (Matrix I I Rounding.S)ˣ} {x y : I → Rounding.S}

open Williams.Restriction.Truncation
variable {D₀ : Type} [AddCommGroup D₀] [Module Bridge.Z D₀]
  {g₀ g₁ : Bridge.Slots I → D₀}
  {U B : Matrix I I Bridge.Z} {a₀ : Matrix I Unit Bridge.Z}
  {b₀ : Matrix Unit I Bridge.Z}

variable {A A' : ℝ → Matrix I I Rounding.S} {X₀ Y₀ : ℝ → I → ℝ}
  {F₀ T₀ : ℝ → (Matrix I I Rounding.S)ˣ} {α : ℝ}

def column (t : Bridge.Calibration k p q z₀ h) :=
  straight (first t.f t.r p) (first t.f t.r q)

theorem bright (t : Bridge.Calibration k p q z₀ h) :
    Transport.Bright (column t) :=
  fun _ hs => (straight_ratio t.source.column t.target.column hs).pos

theorem Arc.selections (a : Arc t A) :
    ∃ w : ℝ → V, Crossing.Pair h t.r t.R A (reverseOf A) (column t) w ∧
      Transport.CPath (column t) ∧ Transport.CPath w ∧ Transport.Bright w ∧
      PositiveRow h (direct t.w p) (w 0) ∧ PositiveRow h (direct t.w q) (w 1) := by
  obtain ⟨U,L,v,c,g⟩ := a.regular
  have ret (s : ℝ) (hs : s ∈ J) :=
    good_returns t.pole.hr t.window.hk t.window.pos
      (base_lower t.pole.hr.le t.pole.hrR t.low) (a.low s hs) (a.high s hs)
  have y := g.positive_null (bright t) ret
  have pos (s : ℝ) (hs : s ∈ J) : PositiveRow h (A s) (nullRow h t.r v s) := by
    refine ⟨y s hs,?_⟩
    have w := g.null hs
    rw [clear,inner_clear t.positive t.lt (a.peak s hs),vecMul_smul] at w
    exact (smul_eq_zero.mp w).resolve_left g.gap.ne'
  rw [← a.initial,← a.final]
  exact ⟨_,g.as_pair,g.column,g.continuous,y,pos 0 start_in,pos 1 end_in⟩

end WilliamsSSE.Paper.Interpolation
end
