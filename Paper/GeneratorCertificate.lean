import Paper.GeneratorRows

/-! # Minimal nonzero solutions and the full span -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}

def MinimalSolution (s : Finset (I → ℤ)) (x : I → ℕ) : Prop :=
  solves s x ∧ x ≠ 0 ∧ ∀ y, solves s y → y ≠ 0 → y ≤ x → y = x

theorem Generates.minimal (h : Generates s S) (e : x ∈ Generators.thin S) :
    MinimalSolution s x := by
  obtain ⟨a,b⟩ := thin_iff.mp e
  refine ⟨h.sound _ a,h.nonzero _ a,fun y f v g => ?_⟩
  obtain ⟨u,j,t⟩ := h.below f v
  have i := b u j (t.trans g)
  exact le_antisymm g (i ▸ t)

theorem Generates.mem (h : Generates s S) (e : MinimalSolution s x) : x ∈ S := by
  obtain ⟨v,f,b⟩ := h.below e.1 e.2.1
  exact (e.2.2 v (h.sound v f) (h.nonzero v f) b) ▸ f

theorem Generates.iff (h : Generates s S) : Span S x ↔ solves s x := by
  refine ⟨fun p => ?_,h.all _⟩
  induction p with
  | zero => intro v _; simp [value]
  | gen v => exact h.sound _ v
  | add _ _ a b => exact sum_sol a b

variable [DecidableEq I]

theorem axes_thin (h : x ∈ axes I) : x ∈ thin (axes I) := by
  apply thin_iff.mpr
  refine ⟨h,?_⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  intro y p q
  obtain ⟨j,_,rfl⟩ := mem_image.mp p
  have g := q j
  by_cases e : i = j
  · subst i; rfl
  simp [e] at g

theorem minimal (L : List (I → ℤ)) :
    x ∈ generate L ↔ MinimalSolution L.toFinset x := by
  refine ⟨?_,(generates L).mem⟩
  cases L with
  | nil => exact fun h => (initial I).minimal (axes_thin h)
  | cons w L =>
    rw [generate,List.toFinset_cons]
    exact ((generates L).add w).minimal

theorem all_solutions (L : List (I → ℤ)) :
    (∀ w ∈ L, value w x = 0) ↔
      ∃ a : ↥(generate L) → ℕ, ∑ g : ↥(generate L), a g • g.val = x := by
  rw [← LinearSets.Span.linear, (generates L).iff]
  simp [solves]

theorem independent {L B : List (I → ℤ)} (p : L.toFinset = B.toFinset) :
    generate L = generate B := by
  ext v
  rw [minimal,minimal,p]

end WilliamsSSE.Paper.Generators
end
