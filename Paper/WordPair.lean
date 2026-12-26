import Paper.WordCheck

/-! # Unique products of every encoded valid word -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}


open LinearSets

theorem unique_pair {x y : Square} {w : WilliamsSSE.Word} (h : ValidWord x y w) :
    ∃ z, inspect y.2 w x.2 = {z} := by
  induction w generalizing x with
  | nil =>
    change x = y at h
    subst y
    refine ⟨(1,1),?_⟩
    simp [inspect,initial]
  | cons a w ih =>
    obtain ⟨t,u,v⟩ := a
    rw [ValidWord] at h
    obtain ⟨p,t'⟩ := h
    obtain ⟨z,e⟩ := ih t'
    dsimp only at e
    rw [inspect,if_pos p,e,image_singleton]
    exact ⟨_,rfl⟩

theorem inspect_eq {w : WilliamsSSE.Word} {z : Pair m n} (p : z ∈ inspect B w A) :
    inspect B w A = {z} := by
  obtain ⟨b,e⟩ := unique_pair (inspect_ok p).1
  change inspect B w A = {b} at e
  rw [e,mem_singleton] at p
  rwa [p]

end WilliamsSSE.Paper.Words
end
