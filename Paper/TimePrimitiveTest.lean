import Paper.TimeClimbCost
import Paper.ImageCompare
import Paper.PrescribeLabels

/-! # A primitive comparison without any search over witnesses -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Matrix Finset Williams.PositiveDelay
open ImageBasis (Layer)
namespace Stair
variable {m₀ n₀ k l N d r i : ℕ} {F : Pivot.Z m₀ m₀} {G : Pivot.Z n₀ n₀}
  {U : Pivot.Z m₀ n₀} {C : Pivot.Z m₀ k} {D : Pivot.Z m₀ r}
open Williams
open WilliamsSSE.Signed (Mat Chain)
open Route (Runs Letter fees raw price)
variable {h : 0<N} {H : Pivot.Z k k} {V : Pivot.Z n₀ k} {v z : SG.Vector N}
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Linear (Lifts)
open Prescription (Admissible comparisonLag compareLevel)
open IntegerAlgorithm (bitBound bitBound_ok)
variable {A : Mat m₀ m₀} {B : Mat n₀ n₀}

def result (A : Mat m₀ m₀) (B : Mat n₀ n₀) (U : Pivot.Z m₀ n₀) (l N : ℕ) : Prop :=
  if h : 0<N then Transport.endpoint h A - Transport.endpoint h B +
      totalCharges h (ints A) (ints B) U l ∈ SG.group A N
  else True

def primitive (A : Mat m₀ m₀) (B : Mat n₀ n₀) (U : Pivot.Z m₀ n₀) :=
  result A B U (comparisonLag m₀ n₀ (bitBound U)) (compareLevel m₀)

theorem primitive_iff (a : PrimitiveGraph A) (b : PrimitiveGraph B)
    (w : Admissible A B U) : primitive A B U ↔ Lifts A B U := by
  let N := compareLevel m₀
  let l := comparisonLag m₀ n₀ (bitBound U)
  have u := bitBound_ok (ints A)
  have v := bitBound_ok (ints B)
  have x := bitBound_ok U
  change result A B U l N ↔ _
  unfold result
  split
  next h =>
    obtain ⟨Y,z,_⟩ := Stationary.specified_inverse u v x w.stationary
    have p : 0<l := by unfold l comparisonLag PosLag.lag PosLag.right;omega
    obtain ⟨c,d,e⟩ := (literal (l:=l) h z.forward z.first z.second p).cost
    rw [Prescription.primitive_test a b w d]
    constructor
    · intro r
      have q := (SG.group A N).sub_mem r e
      rwa [sub_sub_cancel] at q
    · intro r
      have q := (SG.group A N).add_mem e r
      rwa [sub_add_cancel] at q
  next h =>
    obtain ⟨z,_,e⟩ := (Prescription.comparison a b w u v x).2
    have q : z = 0 := funext fun i => (h (Nat.zero_lt_of_lt i.isLt)).elim
    rw [e,q]
    exact iff_of_true trivial (AddSubgroup.zero_mem _)

open Classical in
def test : Prescription.Numbered := fun A B U => decide (primitive A B U)

theorem test_iff (A : Mat m₀ m₀) (B : Mat n₀ n₀) (U : Pivot.Z m₀ n₀) :
    test A B U = true ↔ primitive A B U := by simp [test]

theorem good : Prescription.GoodNumbered test :=
  fun a b w => (test_iff _ _ _).trans (primitive_iff a b w)

end Stair

end WilliamsSSE.Paper.Fast
end
