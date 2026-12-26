import Paper.GeneratorRow

/-! # Simultaneous deletion of dominated nonzero generators -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}

def thin (S : Finset (I → ℕ)) := smallest 0 S

theorem thin_iff : x ∈ thin S ↔ x ∈ S ∧ ∀ y ∈ S, y ≤ x → y = x := by
  simp [thin,smallest_mem,covers_iff,value]

theorem Generates.below (p : Generates s S) (v : solves s x) (z : x ≠ 0) :
    ∃ y ∈ S, y ≤ x := by
  obtain ⟨L,g,rfl⟩ := span_list.mp (p.all _ v)
  cases L with
  | nil => exact (z rfl).elim
  | cons y L =>
    rw [List.sum_cons]
    exact ⟨y,g y List.mem_cons_self,fun i => Nat.le_add_right _ _⟩

theorem Generates.thin (p : Generates s S) : Generates s (Generators.thin S) := by
  refine ⟨fun _ e => p.nonzero _ (thin_iff.mp e).1,
    fun _ e => p.sound _ (thin_iff.mp e).1,?_⟩
  intro x a
  generalize h : volume x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases z : x = 0
    · rw [z]; exact .zero
    obtain ⟨y,b,f⟩ := p.below a z
    obtain ⟨u,g,c⟩ := select 0 b
    have w := (smallest_mem.mp g).1
    have l := c.le.trans f
    have e := smaller l (p.nonzero _ w)
    rw [h] at e
    have r := ih _ e _ (diff_sol a (p.sound _ w) l) rfl
    have t := r.add (.gen g)
    rwa [sub_plus l] at t

end WilliamsSSE.Paper.Generators
end
