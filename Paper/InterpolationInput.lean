import Paper.InterpolationRow

/-! # Compatibility of both allowed choices of diagonal with the path estimates -/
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


open Normalization

theorem input (t : Bridge.Calibration k p q z₀ h)
    (bg : t.b = σ.budget) (pr : t.θ = σ.tolerance)
    (a : HighPart σ t.r t.R (2*k) H₀ (first t.f t.r p) (last t.f t.r p))
    (b : HighPart σ t.r t.R (2*k) H₁ (first t.f t.r q) (last t.f t.r q))
    (u : LowPart σ t.R (2*k) v)
    (base : t.base = v ∨ ∃ i, start t.base = start v - single i i (X^(2*k)) ∧
      t.R^(2*k) ≤ σ.val 2 (-300)) : ScaleData σ t := by
  refine ⟨bg,pr,a.left,b.left,?_⟩
  intro i j n hn
  have empty : rtn t.r (start v) i j n = 0 := by
    rw [rtn,wt,diag_eq,sub_sub_cancel,diagonal_apply]
    split
    · rw [u.ends i n hn,zero_mul]
    simp
  rcases base with eq | ⟨m,e,z⟩
  · rw [eq,empty]
    exact σ.nonneg _ _
  have h₀ := t.pole.hr.le
  have h₁ := (pow_le_pow_left₀ h₀ t.pole.hrR (2*k)).trans z
  have pk := (Bound.single (σ.nonneg _ _) m m
    ((Size.xpow h₀ (2*k)).relax h₁)).peak h₀
  have h : Peak t.r (σ.val 2 (-300)) (start v - start t.base) := by
    rw [e,sub_sub_cancel]
    exact pk
  simpa only [empty,sub_nonpos] using h.lower i j n

end WilliamsSSE.Paper.Interpolation
end
