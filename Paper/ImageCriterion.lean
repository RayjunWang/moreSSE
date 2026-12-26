import Paper.PrescribeReduce
import Paper.PrimitiveCut
import Paper.SignedVector
import Paper.StationaryFixed

/-! # The sign-gyration criterion evaluated at the supplied signed matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Paper.Pivot (Z Small)
open WilliamsSSE.Signed (Mat Chain)
variable {m n a b N t k l : ℕ} {A : Mat m m} {B : Mat n n} {X : Z m n}

theorem Admissible.signed (w : Admissible A B X) :
    ∃ Y l, PositiveDelay.Signed (ints A) (ints B) X Y l := by
  obtain ⟨k,U,V,l,r,e⟩ := w.witness
  have z := PositiveDelay.lag_iff.mpr r
  refine ⟨ints B^k*ints V,l,w.intertwines,(z.delay 0 k).reverse,?_,?_⟩
  · rw [← Matrix.mul_assoc,← intertwine w.intertwines,← e,z.first]
  rw [intertwine z.reverse,Matrix.mul_assoc,← e,z.second]

theorem Admissible.stationary (w : Admissible A B X) : Stationary.Prescribed A B X :=
  Stationary.fixed_lag_iff.mpr w.signed

theorem primitive_test (a : PrimitiveGraph A) (b : PrimitiveGraph B)
    (w : Admissible A B X) {z : SG.Vector (Primitive.cutoff (m*m+m*m))}
    (h : Chain (SG.rule _) (ints A) (ints B) X z) :
    Lifts A B X ↔ z ∈ SG.group A _ := by
  obtain ⟨k,U,V,l,r,e⟩ := w.witness
  let N := Primitive.cutoff (m*m+m*m)
  have y : SG.WordCost N A B U (k • Stationary.timeValue A N + z) := by
    refine ⟨0,?_⟩
    rw [pow_zero,Matrix.one_mul,e]
    exact (Stationary.time_power A N k).join h
  have d := (SG.group A N).nsmul_mem (Stationary.time_allowed A N) k
  have u : k • Stationary.timeValue A N + z ∈ SG.group A N ↔ z ∈ SG.group A N :=
    ⟨fun p => by simpa using (SG.group A N).sub_mem p d,fun p => (SG.group A N).add_mem d p⟩
  rw [lift_iff e]
  by_cases t : m=1 ∧ A=1
  · have g : Realizes A B U := by
      let _ := b.1
      rcases Growth.dichotomy b with ⟨_,v⟩|⟨p,hp,v⟩
      · exact SG.trivial_pair r t.2 v
      exact (SG.no_growth r t.1 t.2 hp v).elim
    exact ⟨fun p => u.mp (SG.necessary p y),fun _ => g⟩
  exact (vector_criterion a b r (Primitive.quadratic_tail a t) _ y).trans u

end WilliamsSSE.Paper.Prescription
end
