import Paper.CharacterCutoff
import Paper.ShortCriterion

/-!
# The prescribed periodic action test in actual path coordinates
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

open Stationary Williams.Components Conjugacy
variable {m n N : ℕ} {A : Mat m m} {B : Mat n n}

/-- The target list is the sign-gyration vector of the supplied finite map. -/
def target (q : ShortMap N A B) : List ℕ :=
  List.ofFn (fun i => ((SG.plan N).value q.tables i).val)

theorem prescribed :
    ∃ solve : Request × List ℕ → ℕ, Computable solve ∧
    ∀ {m n N : ℕ} {A : Mat m m} {B : Mat n n} {g : D A ≃ₗ[ℤ] D B}
      {u t : Digits} {d a : ℕ}, Valid (pack A B u t d a) →
      Describes g.symm.toLinearMap (read m n u) a →
      PrimitiveGraph A → PrimitiveGraph B → HasLongPeriods A N → Ordered g →
      ∀ q : ShortMap N A B,
        (solve ((pack A B u t d a,N),target q) = 1 ↔ Prescribed g.symm q) := by
  obtain ⟨f,c,h⟩ := algorithm
  refine ⟨matchTest f,match_computable c,?_⟩
  intro m n N A B g u t d a p r e e' l s q
  rw [prescribed_iff]
  exact h.marked p r e e' ((all_later _ _).mp l) s q.tables

end WilliamsSSE.Paper.CharacterAlgorithm
end
