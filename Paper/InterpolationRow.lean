import Paper.InterpolationScale

/-! # The common scale of the leading row is preserved -/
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


theorem limit_bounds (u : ScaleData σ t) (a : Arc t A)
    (m : Multipliers k d t.r A (column t) P₁ Q₁ P Q)
    (hs : s ∈ J) (i j : I) :
    σ.val 2 (-900) ≤ column t s i * tail t Q s j ∧
    column t s i * tail t Q s j ≤ σ.val 2 503 := by
  have v := limit a m hs i j
  constructor
  · apply ge_of_tendsto v
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    exact (estimates u a hs i j n hn).1
  apply le_of_tendsto v
  filter_upwards [eventually_ge_atTop (2*k)] with n hn
  exact (estimates u a hs i j n hn).2

theorem tail_bounds (u : ScaleData σ t) (a : Arc t A)
    (m : Multipliers k d t.r A (column t) P₁ Q₁ P Q)
    (hs : s ∈ J) (j : I) :
    σ.val 1 (-920) ≤ tail t Q s j ∧ tail t Q s j ≤ σ.val 1 623 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((show 0 < 3 by decide).trans_le t.count)
  obtain ⟨lb,ub⟩ := limit_bounds u a m hs i j
  obtain ⟨x,y⟩ := u.column_bounds hs i
  have xp := bright t s hs i
  constructor
  · apply le_of_mul_le_mul_left _ xp
    exact (σ.product xp.le y le_rfl (by decide)).trans lb
  apply le_of_mul_le_mul_left _ xp
  apply ub.trans
  have z := mul_le_mul_of_nonneg_right x (σ.nonneg 1 623)
  rw [σ.times] at z
  exact z

end WilliamsSSE.Paper.Interpolation
end
