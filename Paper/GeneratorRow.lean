import Paper.GeneratorExact

/-! # Keeping exactly the zero values of a newly imposed row -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}

def zeros (w : I → ℤ) (S : Finset (I → ℕ)) := S.filter fun x => value w x = 0

theorem row_sol : solves (insert w s) x ↔ solves s x ∧ value w x = 0 := by
  simp [solves,and_comm]

theorem one_row (p : Generates s S) (h : Handled w S S) :
    Generates (insert w s) (zeros w S) := by
  refine ⟨fun x b => p.nonzero x (mem_filter.mp b).1,?_,?_⟩
  · intro x b
    obtain ⟨u,i⟩ := mem_filter.mp b
    exact row_sol.mpr ⟨p.sound _ u,i⟩
  intro x b
  obtain ⟨a,r⟩ := row_sol.mp b
  obtain ⟨L,t,q,g⟩ := (exact_sum p h a).between
  refine span_list.mpr ⟨L,fun y e => mem_filter.mpr ⟨t _ e,?_⟩,q⟩
  have v := (covers_iff.mp (g _ e)).2
  omega

theorem Generates.add (p : Generates s S) (w : I → ℤ) :
    Generates (insert w s) (zeros w (complete w S)) := by
  apply one_row (p.close w)
  rw [complete_eq]
  exact (result w S).2

end WilliamsSSE.Paper.Generators
end
