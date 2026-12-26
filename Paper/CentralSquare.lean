import Paper.CentralThreeRoots

/-! # Completeness modulo squares in the quintic example -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
open Criteria
variable {n : ℕ} {A : Mat n n} {g : Fin n → ℤ}

theorem Criteria.ordered_bound [NeZero n] [Fact (Irreducible (poly A))]
    (p : ℕ) [Fact p.Prime] (a : IsUnit (ints A)) :
    Module.Finite (ZMod p) (Powers (group A true) p) ∧
    Module.finrank (ZMod p) (Powers (group A true) p) ≤ limit A := by
  obtain ⟨F,w⟩ := covers (p:=p) (Criteria.faithful a) (project (group A true) p)
  have t : Function.Surjective F := by
    intro x
    obtain ⟨y,h⟩ := project_onto (Multiplicative.ofAdd x)
    obtain ⟨v,e⟩ := w y
    exact ⟨v,e.trans (congrArg Multiplicative.toAdd h)⟩
  refine ⟨Module.Finite.of_surjective F t,(LinearMap.finrank_le_finrank_of_surjective t).trans ?_⟩
  rw [mod_dimension (↥(lattice (logarithm A)))]
  exact (lattice (logarithm A)).finrank_le.trans unit_bound

namespace Model5

theorem minor_eq : minor (p:=2) v sample = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact bit0_0
  · exact bit0_1
  · exact bit1_0
  · exact bit1_1

theorem square_basis :
    Function.Bijective (linear (p:=2) (bundle (p:=2) v)) ∧ Complete 2 sample := by
  obtain ⟨t,r⟩ := ordered_bound 2 unimodular
  rw [limits.1] at r
  have d : (minor (p:=2) v sample).det ≠ 0 := by rw [minor_eq,det_one]; exact one_ne_zero
  exact ⟨basis_of_minor r d,complete_of_minor r d⟩

end Model5

end WilliamsSSE.Paper.Central
end
