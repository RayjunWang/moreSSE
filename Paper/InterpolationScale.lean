import Paper.InterpolationLimit

/-! # Quantitative estimates for the whole corrected arc -/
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
variable {P Q : ℝ → (Matrix I I Rounding.S)ˣ}
  {P₁ Q₁ : (Matrix I I Rounding.S)ˣ}


open Estimate
variable {σ : Scale}


structure ScaleData (σ : Scale) (t : Bridge.Calibration k p q z₀ h) : Prop where
  budget : t.b = σ.budget
  accuracy : t.θ = σ.tolerance
  source : ∀ i, σ.val 1 (-120) ≤ first t.f t.r p i ∧ first t.f t.r p i ≤ σ.val 1 20
  target : ∀ i, σ.val 1 (-120) ≤ first t.f t.r q i ∧ first t.f t.r q i ≤ σ.val 1 20
  tail : ∀ i j n, 2*k ≤ n → rtn t.r (start t.base) i j n ≤ σ.val 2 (-300)

theorem bound_le (σ : Scale) : bound σ.budget σ.tolerance ≤ σ.val 2 502 := by
  rw [bound,σ.allowance,Scale.budget,Scale.tolerance,sq,σ.times,σ.times,σ.times]
  refine σ.product (m := 0) (n := 2) (σ.nonneg 0 200) le_rfl ?_ (show (200:ℤ)+302 ≤ 502 by decide)
  exact σ.plus le_rfl (σ.plus le_rfl le_rfl
    (show (200:ℤ)+100 < 301 by decide) (by decide)) (by decide) (by decide)

theorem ScaleData.column_bounds (u : ScaleData σ t) (hs : s ∈ J) (i : I) :
    σ.val 1 (-120) ≤ column t s i ∧ column t s i ≤ σ.val 1 20 := by
  have a := u.source i
  have b := u.target i
  change 0 ≤ s ∧ s ≤ 1 at hs
  simp only [column,straight]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr a.1),
    mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr a.2)]

theorem estimates (u : ScaleData σ t) (a : Arc t A) (hs : s ∈ J) (i j : I) (n : ℕ)
    (hn : 2*k ≤ n) :
    σ.val 2 (-900) ≤ rtn t.r (A s) i j n ∧ rtn t.r (A s) i j n ≤ σ.val 2 503 := by
  have lb := a.high s hs i j n hn
  rw [u.accuracy] at lb
  have y := neg_peak (a.small s hs)
  rw [neg_sub] at y
  have q := y.lower i j n
  rw [u.accuracy,u.budget] at q
  refine ⟨lb,le_trans (sub_le_iff_le_add.mp q) ?_⟩
  exact σ.plus (u.tail i j n hn) (bound_le σ) (by decide) (by decide)

end WilliamsSSE.Paper.Interpolation
end
