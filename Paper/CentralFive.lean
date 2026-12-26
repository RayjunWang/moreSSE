import Paper.CentralVanish5
import Paper.CentralClassification
import Paper.CentralMarker

/-! # The pair of binary matrices of order five -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast

namespace Model5

def tour (i : ℕ) : Fin 5 := if i=0 then 1 else if i=1 then 2 else 0

theorem tail : SG.Tail A 2 := by
  intro d _ h
  apply marker h tour
  · intro i p _
    simp only [tour,if_neg p.ne']
    split <;> decide
  · intro i _
    by_cases z : i=0
    · subst i
      decide +kernel
    by_cases v : i=1
    · subst i
      decide +kernel
    rw [show tour i=0 by simp [tour,z,v],show tour (i+1)=0 by simp [tour,z]]
    decide +kernel
  · rw [show tour (d-1)=0 by rw [tour,if_neg (by omega),if_neg (by omega)]]
    decide +kernel

theorem binary : (∀ i j : Fin 5, A i j ≤ 1) ∧ (∀ i j : Fin 5, B i j ≤ 1) := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  decide +kernel

theorem result : Classified A B :=
  classification
    ⟨inferInstance,9,by decide,fun i j => (A_positive i j).ne'⟩
    ⟨inferInstance,9,by decide,fun i j => (B_positive i j).ne'⟩
    sparse tail unimodular vanishing route_eq crossA crossB delay_eq value

end Model5

end WilliamsSSE.Paper.Central
end

