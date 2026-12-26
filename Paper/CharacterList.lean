import Paper.CharacterComputation

/-!
# Computing all residues up to a variable cutoff
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

def residues (f : Request → ℕ) (z : Request) : List ℕ :=
  (List.range z.2).map fun i => f (z.1,i)

theorem residues_computable {f : Request → ℕ} (hf : Computable f) :
    Computable (residues f) := by
  let step := fun (x : Request) (y : ℕ × List ℕ) => y.2 ++ [f (x.1,y.1)]
  have h : Computable₂ step :=
    Computable.list_append.comp (snd.comp snd).to_comp
      (Computable.list_cons.comp
        (hf.comp ((fst.comp fst).pair (fst.comp snd)).to_comp) (Computable.const []))
  apply (Computable.nat_rec (snd (α := Presentation) (β := ℕ)).to_comp
    (Computable.const []) h).of_eq
  intro x
  unfold residues
  generalize x.2 = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append]
    exact congrArg (fun z => z ++ [f (x.1,k)]) ih

theorem residues_value {f : Request → ℕ} (h : Computes f) {p : Presentation}
    {g : Stationary.D (src p) ≃ₗ[ℤ] Stationary.D (dst p)} (hp : Valid p)
    (d : Stationary.Describes g.symm.toLinearMap (left p) (level p))
    {N : ℕ} {v : SG.Vector N} (w : Forward.WordValue N g v) :
    residues f (p,N) = List.ofFn (fun i => (v i).val) := by
  apply List.ext_getElem
  · simp [residues]
  · intro i _ hi
    have e : i < N := by simpa using hi
    simpa [residues] using h.2 p hp d w ⟨i,e⟩

end WilliamsSSE.Paper.CharacterAlgorithm
end
