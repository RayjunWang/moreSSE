import Paper.PlaceTwoBases

/-! # Cycles based at vertex one in both examples -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
open Criteria

open scoped Fin.CommRing Fin.NatCast

def SimpleCycle {n d : ℕ} [NeZero n] [NeZero d] (M : Mat n n) (f : Fin d → Fin n) :=
  f 0 = 0 ∧ (∀ i j, f i = f j → i = j) ∧ ∀ i, 0 < M (f i) (f (i+1))

theorem Model5.cycles :
    SimpleCycle Model5.A id ∧ SimpleCycle Model5.B id ∧
    SimpleCycle Model5.A ![0,1,2] ∧ SimpleCycle Model5.B ![0,2,3] ∧
    Model5.A 0 0 = 1 ∧ Model5.B 0 0 = 1 := by
  unfold SimpleCycle
  repeat' first | apply And.intro | decide +kernel

theorem Model7.cycles :
    SimpleCycle Model7.A ![0,2,1] ∧ SimpleCycle Model7.A ![0,4,6] ∧
    SimpleCycle Model7.A ![0,3,2,1] ∧ SimpleCycle Model7.A ![0,4,6,5,1] := by
  unfold SimpleCycle
  repeat' first | apply And.intro | decide +kernel

end WilliamsSSE.Paper.Central
end
