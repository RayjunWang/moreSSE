import Paper.CycleAtLevel

/-!
# Adding two identity slots to a polynomial presentation
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cycles
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer Williams.StationaryTriangles
open WilliamsSSE.Bridge WilliamsSSE.Rotation WilliamsSSE.Detection
open Matrix Polynomial Filter WilliamsSSE.Delay Williams.PositiveDelay
variable {N k m d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
open scoped Fin.NatCast Fin.CommRing

abbrev Four := Fin 2 ⊕ Fin 2

def paddedMatrix (P : Matrix (Fin 2) (Fin 2) Z) : Matrix Four Four Z :=
  fromBlocks P 0 0 1

def paddedNames (x : Fin 2 → M) : Four → M := Sum.elim x 0

theorem padded_eval (x : Fin 2 → M) (v : Four → Z) :
    Marks.ev (paddedNames x) v = Marks.ev x (v ∘ Sum.inl) := by
  simp [Marks.ev,Fintype.sum_sum_type,paddedNames]

theorem padded_model {P : Matrix (Fin 2) (Fin 2) Z} {x : Fin 2 → M}
    (s : Model P x) : Model (paddedMatrix P) (paddedNames x) := by
  constructor
  · intro a
    obtain ⟨v,rfl⟩ := s.spans a
    exact ⟨Sum.elim v 0,padded_eval _ _⟩
  intro v
  rw [padded_eval,s.exactness]
  constructor
  · rintro ⟨y,h⟩
    refine ⟨Sum.elim y (v ∘ Sum.inr),?_⟩
    rw [paddedMatrix,fromBlocks_mulVec,zero_mulVec,zero_mulVec,one_mulVec,zero_add,add_zero]
    funext i
    cases i with
    | inl i => exact congrFun h i
    | inr i => rfl
  rintro ⟨y,rfl⟩
  rw [paddedMatrix,fromBlocks_mulVec,zero_mulVec,zero_mulVec,one_mulVec,zero_add,add_zero]
  exact ⟨_,rfl⟩

theorem padded_initial (d : ℕ) : Elementary.layer (paddedMatrix (Switch.pair d)) 0 = 1 :=
  based_sum (Switch.initial d) (by
    change Elementary.aug.mapMatrix (1 : Matrix (Fin 2) (Fin 2) Z) = 1
    rw [map_one])

end WilliamsSSE.Paper.Cycles
end
