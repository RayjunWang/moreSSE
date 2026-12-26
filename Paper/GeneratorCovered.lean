import Paper.GeneratorPass

/-! # Every old pair and every newly examined pair has a representative -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}

def Handled (w : I → ℤ) (T S : Finset (I → ℕ)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, 0 < value w x → value w y < 0 → ∃ u ∈ S, Covers w u (x+y)

theorem Handled.advance (p : Handled w T S) : Handled w S (pass w T S) := by
  intro x e y f a b
  by_cases h : ∃ u ∈ S, Covers w u (x+y)
  · obtain ⟨u,h,t⟩ := h
    exact ⟨u,keep w T S h,t⟩
  have q : (x,y) ∈ pending T S := by
    apply mem_sdiff.mpr
    refine ⟨mem_product.mpr ⟨e,f⟩,fun g => ?_⟩
    obtain ⟨r,t⟩ := mem_product.mp g
    exact h (p x r y t a b)
  have r : x+y ∈ proposals w T S := by
    refine mem_filter.mpr ⟨?_,fun z d v => h ⟨z,d,v⟩⟩
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨q,a,b⟩,rfl⟩
  obtain ⟨v,hv,vz⟩ := select w r
  exact ⟨v,mem_union_right _ hv,vz⟩

/-- The first component stores the preceding list, so pairs can be skipped in the next pass. -/
def round (w : I → ℤ) (S : Finset (I → ℕ)) :
    ℕ → Finset (I → ℕ) × Finset (I → ℕ)
  | 0 => (∅,S)
  | j+1 => let r := round w S j; (r.2,pass w r.1 r.2)

def current (w : I → ℤ) (S : Finset (I → ℕ)) (n : ℕ) := (round w S n).2

theorem current_succ : current w S (n+1) = pass w (round w S n).1 (current w S n) := rfl

theorem seen (w : I → ℤ) (S : Finset (I → ℕ)) (n : ℕ) :
    Handled w (round w S n).1 (current w S n) := by
  induction n with
  | zero =>
    intro _ h
    exact (notMem_empty _ h).elim
  | succ n ih => exact ih.advance

end WilliamsSSE.Paper.Generators
end
