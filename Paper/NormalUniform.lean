import Paper.NormalFull
import Paper.NormalChoices

/-! # The error estimate is independent of the phase instructions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h r R u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}

open Williams.PositiveDelay Bridge

variable {K : Type} [Fintype K] [DecidableEq K]
    {pr : Parameters t q m N l j h ν R₀ ρ}

/-- Applied to either output of Paired.phases, this uses exactly the
same loss and the same leading scale as on the original board. -/
theorem Chosen.uniform (a : Chosen T pr) (hs : 0 < h) (vs : 0 < ν)
    {A : Matrix (Fin n) (Fin n) ℕ} {B : Board K}
    {z : Bridge.Z} {w : Rounding.S} {v : K → Rounding.S}
    (e : After pr.s pr.r pr.R pr.f k A B z w v) :
    ∃ H, 1 - schur w B.D B.entrance B.exit = Matrix.diagonal v + H ∧
      TailEstimates T (factorBase T ν h) pr.rad.positive k H
        (leading pr.f pr.r B.entrance) (leading pr.f pr.r B.exit) ∧
      ∃ d : Polynomial ℝ, PowerSeries.constantCoeff (d:Rounding.S) = 1 ∧
        ∀ i j, ∃ p : Polynomial ℝ, (d:Rounding.S) *
          (H - poleTerm pr.r k (leading pr.f pr.r B.entrance)
            (leading pr.f pr.r B.exit)) i j = (p:Rounding.S) := by
  obtain ⟨H,u,y,o⟩ := e.terms
  exact ⟨H,u,a.tail hs vs y,o⟩

end WilliamsSSE.Paper.Normalization
end
