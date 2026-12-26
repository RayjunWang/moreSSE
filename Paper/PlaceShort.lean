import Paper.PlaceCycles

/-! # Short orbit counts and the common period cutoff -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
open Criteria

open Periods Orbits

theorem short_orbits {n a : ℕ} {X Y : Mat n n}
    (c : Classified X Y) (s : Second.Sparse X) (t : SG.Tail X 2) (f : X.trace = a) :
    count 1 X = a ∧ count 1 Y = a ∧ count 2 X = 0 ∧ count 2 Y = 0 ∧
    SG.Tail Y 2 ∧ SG.group X 2 = ⊥ := by
  obtain ⟨_,_,l⟩ := c.lag_seven
  rw [← Streams.equal_count l 1,← Streams.equal_count l 2,Second.fixed_points]
  refine ⟨f,f,s.none,s.none,?_,s.trivial⟩
  intro d _ h
  rw [← Streams.equal_count l d]
  exact t d h

theorem Model5.short :
    count 1 Model5.A = 1 ∧ count 1 Model5.B = 1 ∧
    count 2 Model5.A = 0 ∧ count 2 Model5.B = 0 ∧
    SG.Tail Model5.B 2 ∧ SG.group Model5.A 2 = ⊥ := by
  apply short_orbits Model5.result Model5.sparse Model5.tail
  simp only [Matrix.trace,Fin.sum_univ_succ]
  decide +kernel

theorem Model7.short :
    count 1 Model7.A = 0 ∧ count 1 Model7.B = 0 ∧
    count 2 Model7.A = 0 ∧ count 2 Model7.B = 0 ∧
    SG.Tail Model7.B 2 ∧ SG.group Model7.A 2 = ⊥ := by
  apply short_orbits Model7.result Model7.sparse Model7.tail
  simp only [Matrix.trace,Fin.sum_univ_succ]
  decide +kernel

end WilliamsSSE.Paper.Central
end
