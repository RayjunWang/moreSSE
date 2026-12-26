import Paper.CharacterIndependence

/-!
# A total coordinate algorithm with zero output on invalid lag data
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

open Stationary

def value (z : Request × Guess) : ℕ := by
  classical
  exact if Valid z.1.1 then answer z else 0

theorem value_prim : Primrec value := by
  classical
  exact Primrec.ite (valid_prim.comp (fst.comp fst)) answer_prim (Primrec.const 0)

def Computes (f : Request → ℕ) : Prop :=
  (∀ p j, ¬ Valid p → f (p,j) = 0) ∧
  ∀ (p : Presentation) {g : D (src p) ≃ₗ[ℤ] D (dst p)},
    Valid p → Describes g.symm.toLinearMap (left p) (level p) →
    ∀ {N : ℕ} {v : SG.Vector N}, Forward.WordValue N g v →
      ∀ i : Fin N, f (p,i.val) = (v i).val

theorem compute : ∃ f : Request → ℕ, Computable f ∧ Computes f := by
  obtain ⟨s,hs,h⟩ := chooseCandidate
  refine ⟨fun x => value (x,s x), value_prim.to_comp.comp (Computable.id.pair hs), ?_, ?_⟩
  · intro p j hp
    simp [value,hp]
  · intro p g hp d N v w i
    simpa only [value,if_pos hp] using correct d w i (h (p,i.val) hp)

end WilliamsSSE.Paper.CharacterAlgorithm
end
