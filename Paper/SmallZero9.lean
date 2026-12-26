import Paper.SmallLists

/-! # Coefficient, row-sum and support checks at 9 levels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}
variable {l : List ℕ} {c : PairTable}

theorem zero9 : Data 8 (weight nine) (part nine) (blocks nine zeroTable) (twoRows zeroTable) (0:SG.Vector 2) :=
  table (by decide +kernel) (by decide +kernel) (table_zero (by decide))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem zero9_support : Supported nine zeroTable 8 2 2 := by
  unfold Supported
  simp only [Slot,Sum.forall]
  decide +kernel

end WilliamsSSE.Paper.SmallGraphs
end

