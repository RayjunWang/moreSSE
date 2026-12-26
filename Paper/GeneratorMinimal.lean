import Paper.GeneratorOrder

/-! # Selecting incomparable proposals while retaining every comparison -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}

def smallest (w : I → ℤ) (S : Finset (I → ℕ)) :=
  S.filter fun x => ∀ y ∈ S, Covers w y x → y = x

theorem smallest_mem : x ∈ smallest w S ↔ x ∈ S ∧ ∀ y ∈ S, Covers w y x → y = x :=
  mem_filter

theorem select (w : I → ℤ) (p : x ∈ S) :
    ∃ y ∈ smallest w S, Covers w y x := by
  let s := S.filter (fun y => Covers w y x)
  have u : s.Nonempty := ⟨x,mem_filter.mpr ⟨p,le_refl _⟩⟩
  obtain ⟨y,e,h⟩ := exists_min_image s volume u
  obtain ⟨a,b⟩ := mem_filter.mp e
  refine ⟨y,smallest_mem.mpr ⟨a,?_⟩,b⟩
  intro z m g
  by_contra d
  exact (volume_strict g.le d).not_ge (h z (mem_filter.mpr ⟨m,g.trans b⟩))

theorem antichain (p : x ∈ smallest w S) (q : y ∈ smallest w S)
    (e : Covers w x y) : x = y :=
  (smallest_mem.mp q).2 _ (smallest_mem.mp p).1 e

end WilliamsSSE.Paper.Generators
end
