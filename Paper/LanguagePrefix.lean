import Paper.MassBound

/-! # Paths written as lists of individual edges -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Language
open Matrix Finset Filter
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j : I}
  {n : ℕ}

/-- The last coordinate distinguishes parallel edges. -/
abbrev From (A : Matrix I I ℕ) (i : I) := Σ j, Fin (A i j)

abbrev Letter (A : Matrix I I ℕ) := Σ i, From A i

def join (i : I) (e : From A i) (s : List (Letter A)) : List (Letter A) :=
  ⟨i,e⟩ :: s

omit [Fintype I] [DecidableEq I] in
theorem join_injective (i : I) (e : From A i) : Function.Injective (join i e) := by
  intro s t h
  exact (List.cons.inj h).2

def atVertex (A : Matrix I I ℕ) : ℕ → I → Finset (List (Letter A))
  | 0, _ => {[]}
  | k+1, i =>
    univ.biUnion fun e : From A i => (atVertex A k e.1).image (join i e)

theorem atVertex_succ {w : List (Letter A)} :
    w ∈ atVertex A (n+1) i ↔
    ∃ e : From A i, ∃ s ∈ atVertex A n e.1, join i e s = w := by
  simp only [atVertex,mem_biUnion,mem_univ,true_and,mem_image]

theorem atVertex_card (A : Matrix I I ℕ) (n : ℕ) (i : I) :
    (atVertex A (n+1) i).card = ∑ j, A i j * (atVertex A n j).card := by
  rw [atVertex,card_biUnion]
  · simp only [card_image_of_injective _ (join_injective _ _)]
    rw [Fintype.sum_sigma]
    simp [sum_const]
  intro e _ b _ ne
  apply disjoint_left.mpr
  intro w v u
  obtain ⟨s,_,rfl⟩ := mem_image.mp v
  obtain ⟨t,_,p⟩ := mem_image.mp u
  have eq : (⟨i,b⟩ : Letter A) = ⟨i,e⟩ := (List.cons.inj p).1
  exact ne (by simpa using eq.symm)

end WilliamsSSE.Paper.Words.Language
end
