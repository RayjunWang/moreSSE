import Paper.GeneratorCost

/-! # Local replacement of two summands of opposite signs -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}
variable {L B C : List (I → ℕ)}

theorem replace_two (p : Generates s S) (h : Handled w S S)
    (e : Uses S (x::y::B)) (a : 0 < value w x) (b : value w y < 0)
    (ih : ∀ u, volume u < volume (x::y::B).sum → solves s u → Exact w S u) :
    ∃ L, Uses S L ∧ L.sum = (x::y::B).sum ∧ cost w L < cost w (x::y::B) := by
  have hx := e x List.mem_cons_self
  have hy := e y (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨u,j,r⟩ := h x hx y hy a b
  have m := smaller r.le (p.nonzero _ j)
  have f : volume (x+y-u) < volume (x::y::B).sum := by
    rw [List.sum_cons,List.sum_cons,← add_assoc,add_volume]
    exact m.trans_le (Nat.le_add_right _ _)
  have sol := diff_sol (sum_sol (p.sound x hx) (p.sound y hy)) (p.sound u j) r.le
  obtain ⟨C,d,l,t⟩ := ih _ f sol
  refine ⟨(u::C)++B,?_,?_,?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with i|i
    · rcases List.mem_cons.mp i with rfl|g
      · exact j
      exact d _ g
    exact e _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ i))
  · rw [List.sum_append,List.sum_cons,l,add_comm u,sub_plus r.le,List.sum_cons,
      List.sum_cons,add_assoc]
  · have g := split_cost r
    rw [add_value] at g
    have l' : cost w ((u::C)++B) = cost w (u::C) + cost w B := by
      simp only [cost,List.map_append,List.sum_append]
    rw [l',cost_cons,t,cost_cons,cost_cons]
    omega

end WilliamsSSE.Paper.Generators
end
