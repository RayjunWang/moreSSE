import Paper.StackIterate

/-! # Recomputing a table entry and restoring its caller -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
open Binary (head tail push)
variable {i j k l d m r x y z w : ℕ} {s e t : List ℕ} {p q u : Term}
open Nat (pair)
variable {o : Op}
variable {H D D' M L : ℕ} {E : Env} {g : Cells}

theorem performs_lookup (a : 400≤M) (b : i≤M) (c : y≤M)
    (f : Performs M D (program u::x::d::e) (program u) (pair x (pair d i)) y) :
    Performs M (D+12) (program u::x::(d+1)::e) (mark 14) i y := by
  intro s H l r j
  have h := r
  simp only [low_cons] at h
  have t : Low M (program u::x::d::e) := by simp only [low_cons];exact ⟨h.1,h.2.1,
    Nat.le_of_succ_le h.2.2.1,h.2.2.2⟩
  have k := l.mark (i:=15) a (by decide)
  simp only [List.length_cons] at j
  refine Walk.join (.one on_query (l.mark a (by decide)) r b
    (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (f _ H k t (by simp only [List.length_cons];omega)) ?_
  exact .one on_revert k t c (by simp only [List.length_cons];omega)

/-- The scope contains only the body, the old input and a level index.
Only a call at a smaller level, or a call to an outer table, is available. -/
theorem tables {T : ℕ → Cells} (a : 400≤M) (b : Binds M D E e)
    (emp : ∀ i y, ¬T 0 i y)
    (entry : ∀ j, j≤d → ∀ i y, T (j+1) i y → i≤M ∧ y≤M)
    (runBody : ∀ j, j≤d → ∀ i y, T (j+1) i y → ∀ c,
      Binds M c (T j::E) (program u::x::j::e) →
      Performs M (c+D') (program u::x::j::e) (program u) (pair x (pair j i)) y)
    (l : ℕ) (h : l≤d) :
    Binds M (D+l*(D'+12)) (T l::E) (program u::x::l::e) := by
  induction l with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    exact .more b (fun i y z => False.elim (emp i y z))
  | succ l ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine .more (b.mono (by omega)) (fun i y z => ?_)
    obtain ⟨hi,hy⟩ := entry l (by omega) i y z
    have t := runBody l (by omega) i y z _ (ih (by omega))
    exact performs_lookup a hi hy t

end Bit

end WilliamsSSE.Paper.Machine
end
