import Paper.CharacterList

/-!
# Every stationary isomorphism admits finite input of the required kind
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

open Stationary
variable {m n : ℕ} {A : Mat m m} {B : Mat n n}

def pack (A : Mat m m) (B : Mat n n) (u t : Digits) (d a : ℕ) : Presentation :=
  ((m,Checks.flatten A),(n,Checks.flatten B),u,t,d,a)

theorem pack_valid {u t : Digits} {d a : ℕ} :
    Valid (pack A B u t d a) ↔
    Williams.PositiveDelay.Signed (ints A) (ints B) (read m n u) (read n m t) d := by
  simp only [Valid, pack, src, dst, left, right, rows, cols, lag, WilliamsSSE.decode,
    Checks.rectangle_flatten]

theorem covers {g : D A ≃ₗ[ℤ] D B} (s : StationaryIso g) :
    ∃ u t d a, Valid (pack A B u t d a) ∧ Describes g.symm.toLinearMap (read m n u) a := by
  obtain ⟨X,Y,a,b,h,_,q⟩ := (Forward.back s).pair
  obtain ⟨u,hu⟩ := read_onto X
  obtain ⟨t,ht⟩ := read_onto Y
  exact ⟨u,t,a+b,a,pack_valid.mpr (by rw [hu,ht]; exact q),by rw [hu]; exact h⟩

theorem packed_result {f : Request → ℕ} (h : Computes f) {g : D A ≃ₗ[ℤ] D B}
    {u t : Digits} {d a N : ℕ} {v : SG.Vector N}
    (p : Valid (pack A B u t d a)) (r : Describes g.symm.toLinearMap (read m n u) a)
    (w : Forward.WordValue N g v) :
    residues f (pack A B u t d a,N) = List.ofFn (fun i => (v i).val) := by
  let K (P : Mat m m) (Q : Mat n n) : Prop :=
    ∀ f' : D P ≃ₗ[ℤ] D Q, Describes f'.symm.toLinearMap (read m n u) a →
      Forward.WordValue N f' v →
      residues f (pack A B u t d a,N) = List.ofFn (fun i => (v i).val)
  have e : K (rectangle m m (Checks.flatten A)) (rectangle n n (Checks.flatten B)) :=
    fun f' h' w' => residues_value h (p := pack A B u t d a) (g := f') p h' w'
  rw [Checks.rectangle_flatten,Checks.rectangle_flatten] at e
  exact e g r w

end WilliamsSSE.Paper.CharacterAlgorithm
end
