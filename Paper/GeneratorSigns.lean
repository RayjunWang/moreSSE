import Paper.GeneratorList

/-! # Strict improvement is possible only when both signs occur -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}
variable {L B C : List (I → ℕ)}

theorem cost_positive (h : ∀ x ∈ L, 0 ≤ value w x) :
    (cost w L : ℤ) = value w L.sum := by
  induction L with
  | nil => simp [cost,value]
  | cons x L ih =>
    have t := ih (fun i e => h _ (List.mem_cons_of_mem _ e))
    have v := h x List.mem_cons_self
    rw [cost_cons,List.sum_cons,add_value]
    omega

theorem cost_negative (h : ∀ x ∈ L, value w x ≤ 0) :
    (cost w L : ℤ) = -value w L.sum := by
  induction L with
  | nil => simp [cost,value]
  | cons x L ih =>
    have t := ih (fun i e => h _ (List.mem_cons_of_mem _ e))
    have v := h x List.mem_cons_self
    rw [cost_cons,List.sum_cons,add_value]
    omega

theorem two_signs (h : (value w L.sum).natAbs < cost w L) :
    (∃ x ∈ L, 0 < value w x) ∧ ∃ y ∈ L, value w y < 0 := by
  constructor
  · by_contra! q
    have c := cost_negative q
    omega
  by_contra! q
  have c := cost_positive q
  omega

theorem two_first (h : (value w L.sum).natAbs < cost w L) :
    ∃ x y B, 0 < value w x ∧ value w y < 0 ∧ List.Perm L (x::y::B) := by
  classical
  obtain ⟨⟨x,hx,p⟩,⟨y,hy,q⟩⟩ := two_signs h
  have b : y ≠ x := by rintro rfl; omega
  have u := List.perm_cons_erase ((List.mem_erase_of_ne b).mpr hy)
  exact ⟨x,y,_,p,q,(List.perm_cons_erase hx).trans (u.cons x)⟩

end WilliamsSSE.Paper.Generators
end
