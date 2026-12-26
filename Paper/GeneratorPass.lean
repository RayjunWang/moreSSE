import Paper.GeneratorMinimal

/-! # One pass over previously unexamined pairs -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}

/-- All ordered pairs except for those examined at earlier stages. -/
def pending (T S : Finset (I → ℕ)) := (S ×ˢ S) \ (T ×ˢ T)

def opposite (w : I → ℤ) (T S : Finset (I → ℕ)) :=
  (pending T S).filter fun p => 0 < value w p.1 ∧ value w p.2 < 0

def proposals (w : I → ℤ) (T S : Finset (I → ℕ)) :=
  ((opposite w T S).image (fun p => p.1 + p.2)).filter
    (fun z => ∀ u ∈ S, ¬ Covers w u z)

def pass (w : I → ℤ) (T S : Finset (I → ℕ)) := S ∪ smallest w (proposals w T S)

theorem keep (w : I → ℤ) (T S : Finset (I → ℕ)) : S ⊆ pass w T S :=
  subset_union_left

theorem proposed (p : z ∈ pass w T S) (h : z ∉ S) : z ∈ proposals w T S :=
  (smallest_mem.mp ((mem_union.mp p).resolve_left h)).1

theorem fresh (p : z ∈ pass w T S) (h : z ∉ S) (q : x ∈ S) : ¬ Covers w x z :=
  (mem_filter.mp (proposed p h)).2 _ q

theorem source (p : z ∈ pass w T S) (h : z ∉ S) :
    ∃ x ∈ S, ∃ y ∈ S, 0 < value w x ∧ value w y < 0 ∧ x+y = z := by
  obtain ⟨⟨x,y⟩,v,e⟩ := mem_image.mp (mem_filter.mp (proposed p h)).1
  obtain ⟨u,b,c⟩ := mem_filter.mp v
  obtain ⟨x',y'⟩ := mem_product.mp (mem_sdiff.mp u).1
  exact ⟨x,x',y,y',b,c,e⟩

end WilliamsSSE.Paper.Generators
end
