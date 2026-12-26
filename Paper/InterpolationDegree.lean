import Paper.InterpolationMultiply

/-! # Transporting a degree bound from the integral endpoint -/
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

variable {A A' : ℝ → Matrix I I Rounding.S} {X₀ Y₀ : ℝ → I → ℝ}
  {F₀ T₀ : ℝ → (Matrix I I Rounding.S)ˣ} {α : ℝ}

theorem degree {U : Matrix I I Bridge.Z} {C : PM}
    (e : Bridge.castM U = castSeries C) (z : ∀ i j, (U i j).natDegree ≤ d) (i j : I) :
    (C i j).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h := congrArg (fun A => A i j) e
  change Bridge.series (U i j) = _ at h
  rw [cast_apply] at h
  rw [← Polynomial.coeff_coe,← h,Bridge.series_coeff,
    Polynomial.coeff_eq_zero_of_natDegree_lt ((z i j).trans_lt hn),Int.cast_zero]

/-- Degree of the matrix as the maximum of the degrees of the entries. -/
def matrixDegree (U : Matrix I I Bridge.Z) :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => (U i j).natDegree

omit [DecidableEq I] in
theorem le_degree (U : Matrix I I Bridge.Z) (i j : I) :
    (U i j).natDegree ≤ matrixDegree U := by
  exact (Finset.le_sup (f := fun j => (U i j).natDegree) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (U i j).natDegree)
      (Finset.mem_univ i))

end WilliamsSSE.Paper.Interpolation
end
