import Paper.PrescribeSignedLabels
import Paper.PrescribeComponents

/-! # A unique query for each communicating class -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay Williams.Components
variable {I : Type} [Fintype I] [LinearOrder I]

theorem class_level (A : Matrix I I ℕ) (i j : I) :
    levelNo A i = levelNo A j ↔ predecessors (ints A) i = predecessors (ints A) j := by
  constructor
  · intro u
    exact (rep_pred A i).symm.trans
      ((congrArg (predecessors (ints A)) (level_rep u)).trans (rep_pred A j))
  exact same_level

theorem one_query (A : Matrix I I ℕ) (i : I) :
    ∃! j : I, levelNo A j = levelNo A i ∧ representative A j = j := by
  refine ⟨representative A i,⟨same_level (rep_pred A i),same_rep (rep_pred A i)⟩,?_⟩
  rintro j ⟨e,b⟩
  exact b.symm.trans (level_rep e)

theorem representative_least (A : Matrix I I ℕ) (i j : I) (e : levelNo A j = levelNo A i) :
    representative A i ≤ j := by
  apply Finset.min'_le (classmates A i) j
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,(class_level A j i).mp e⟩

end WilliamsSSE.Paper.Prescription
end
