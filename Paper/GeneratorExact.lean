import Paper.GeneratorReplace

/-! # A decomposition with no cancellation for each preceding solution -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}
variable {L B C : List (I → ℕ)}

theorem exact_sum (p : Generates s S) (h : Handled w S S)
    (g : solves s z) : Exact w S z := by
  generalize b : volume z = n
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    obtain ⟨L,e,rfl,t⟩ := cheapest w (p.all z g)
    refine ⟨L,e,rfl,le_antisymm ?_ (cost_bounds _ _)⟩
    by_contra! a
    obtain ⟨x,y,B,c,d,r⟩ := two_first a
    have use : Uses S (x::y::B) := fun j m => e j (r.mem_iff.mpr m)
    have eq := r.sum_eq
    have prev (u : I → ℕ) (q : volume u < volume (x::y::B).sum) (v : solves s u) :
        Exact w S u := by
      rw [← eq,b] at q
      exact ih _ q v rfl
    obtain ⟨Z,i,j,k⟩ := replace_two p h use c d prev
    have lo := t Z i (j.trans eq.symm)
    rw [permuted r] at lo
    exact k.not_ge lo

theorem Exact.between (g : Exact w S z) :
    ∃ L, Uses S L ∧ L.sum = z ∧ ∀ x ∈ L, Covers w x z := by
  classical
  obtain ⟨L,g,rfl,h⟩ := g
  refine ⟨L,g,rfl,fun x t => ?_⟩
  have p := List.perm_cons_erase t
  rw [permuted p,p.sum_eq,cost_cons,List.sum_cons,add_value] at h
  rw [p.sum_eq,List.sum_cons,covers_iff,add_value]
  have q := cost_bounds w (L.erase x)
  exact ⟨fun i => Nat.le_add_right _ _,by omega⟩

end WilliamsSSE.Paper.Generators
end
