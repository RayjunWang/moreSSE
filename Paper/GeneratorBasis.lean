import Paper.GeneratorLoop

/-! # Preserving the solutions of the preceding rows -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}

structure Generates (s : Finset (I → ℤ)) (S : Finset (I → ℕ)) : Prop where
  nonzero : ∀ x ∈ S, x ≠ 0
  sound : ∀ x ∈ S, solves s x
  all : ∀ x, solves s x → Span S x

theorem sum_sol (p : solves s x) (q : solves s y) : solves s (x+y) := by
  intro v e
  rw [add_value,p v e,q v e,add_zero]

omit [Fintype I] in
theorem sub_plus (h : y ≤ x) : x-y+y = x :=
  funext fun i => Nat.sub_add_cancel (h i)

theorem diff_sol (p : solves s x) (q : solves s y) (h : y ≤ x) : solves s (x-y) := by
  intro v e
  have a := p v e
  conv at a => lhs; rw [← sub_plus h,add_value,q v e,add_zero]
  exact a

omit [Fintype I] in
theorem span_mono (p : S ⊆ T) (h : Span S x) : Span T x := by
  induction h with
  | zero => exact .zero
  | gen e => exact .gen (p e)
  | add _ _ a b => exact .add a b

theorem Generates.extend (p : Generates s S) (w : I → ℤ) (T : Finset (I → ℕ)) :
    Generates s (pass w T S) := by
  refine ⟨?_,?_,fun x h => span_mono (keep w T S) (p.all x h)⟩
  · intro z e
    by_cases h : z ∈ S
    · exact p.nonzero z h
    obtain ⟨x,a,y,_,_,_,rfl⟩ := source e h
    intro b
    have g : x ≤ (0 : I → ℕ) := b ▸ (show x ≤ x+y from fun i => Nat.le_add_right _ _)
    exact p.nonzero x a (le_antisymm g (fun _ => Nat.zero_le _))
  intro z e
  by_cases h : z ∈ S
  · exact p.sound z h
  obtain ⟨x,a,y,b,_,_,rfl⟩ := source e h
  exact sum_sol (p.sound x a) (p.sound y b)

theorem Generates.close (p : Generates s S) (w : I → ℤ) : Generates s (complete w S) := by
  rw [complete_eq,finish]
  suffices ∀ j, Generates s (current w S j) from this _
  intro j
  induction j with
  | zero => exact p
  | succ j ih => exact ih.extend w (round w S j).1

end WilliamsSSE.Paper.Generators
end
