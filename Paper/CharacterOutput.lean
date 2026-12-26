import Paper.CharacterCoverage

/-!
# Interpreting the list of residues in the finite character group
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

open Stationary
variable {m n N : ℕ} {A : Mat m m} {B : Mat n n}

/-- The entry at index i is the residue in degree i + 1. -/
def unpack (N : ℕ) (l : List ℕ) : SG.Vector N := fun i =>
  ⟨l.getD i.val 0 % (i.val+1), Nat.mod_lt _ (Nat.succ_pos i.val)⟩

theorem unpack_values (v : SG.Vector N) :
    unpack N (List.ofFn fun i => (v i).val) = v := by
  funext i
  apply Fin.ext
  change (List.ofFn fun j => (v j).val).getD i.val 0 % (i.val+1) = (v i).val
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  simpa only [List.getElem_ofFn, Option.getD_some, Fin.eta] using Nat.mod_eq_of_lt (v i).isLt

def Returns (f : Request → List ℕ) : Prop :=
  (∀ p N, ¬ Valid p → f (p,N) = List.replicate N 0) ∧
  ∀ {m n : ℕ} {A : Mat m m} {B : Mat n n} {g : D A ≃ₗ[ℤ] D B}
    {u t : Digits} {d a : ℕ}, Valid (pack A B u t d a) →
    Describes g.symm.toLinearMap (read m n u) a →
    ∀ {N : ℕ} {v : SG.Vector N}, Forward.WordValue N g v →
      f (pack A B u t d a,N) = List.ofFn (fun i => (v i).val)

theorem algorithm : ∃ f, Computable f ∧ Returns f := by
  obtain ⟨s,c,h⟩ := compute
  refine ⟨residues s,residues_computable c,?_,?_⟩
  · intro p N hp
    simp [residues, h.1 p _ hp, List.map_const']
  · intro m n A B g u t d a p r N v w
    exact packed_result h p r w

theorem Returns.word {f : Request → List ℕ} (h : Returns f)
    {g : D A ≃ₗ[ℤ] D B} (s : StationaryIso g) {u t : Digits} {d a : ℕ}
    (p : Valid (pack A B u t d a)) (r : Describes g.symm.toLinearMap (read m n u) a)
    (N : ℕ) : Forward.WordValue N g (unpack N (f (pack A B u t d a,N))) := by
  obtain ⟨v,w,_⟩ := Forward.signed s N
  rw [h.2 p r w,unpack_values]
  exact w

end WilliamsSSE.Paper.CharacterAlgorithm
end
