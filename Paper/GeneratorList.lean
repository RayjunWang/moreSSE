import Paper.GeneratorBasis

/-! # Additive generation and lists of summands -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}
variable {L B C : List (I → ℕ)}

def Uses (S : Finset (I → ℕ)) (L : List (I → ℕ)) : Prop :=
  ∀ x ∈ L, x ∈ S

omit [Fintype I] in
theorem span_list : Span S x ↔ ∃ L, Uses S L ∧ L.sum = x := by
  constructor
  · intro g
    induction g with
    | zero => exact ⟨[],by simp [Uses],rfl⟩
    | gen e => exact ⟨[_],by simpa [Uses] using e,by simp⟩
    | add _ _ p q =>
      obtain ⟨L,h,rfl⟩ := p
      obtain ⟨B,v,rfl⟩ := q
      refine ⟨L++B,?_,List.sum_append⟩
      intro i e
      exact (List.mem_append.mp e).elim (h i) (v i)
  rintro ⟨L,h,rfl⟩
  induction L with
  | nil => exact .zero
  | cons x L ih =>
    rw [List.sum_cons]
    exact .add (.gen (h _ List.mem_cons_self)) (ih (fun _ e => h _ (List.mem_cons_of_mem _ e)))

def cost (w : I → ℤ) (L : List (I → ℕ)) := (L.map (fun x => (value w x).natAbs)).sum

theorem cost_cons : cost w (x::L) = (value w x).natAbs + cost w L := rfl

theorem permuted (p : List.Perm L B) : cost w L = cost w B :=
  (p.map _).sum_eq

theorem cost_bounds (w : I → ℤ) (L : List (I → ℕ)) :
    (value w L.sum).natAbs ≤ cost w L := by
  induction L with
  | nil => simp [cost,value]
  | cons x L ih =>
    rw [cost_cons,List.sum_cons,add_value]
    omega

end WilliamsSSE.Paper.Generators
end
