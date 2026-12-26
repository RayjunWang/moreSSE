import Paper.StackPair

/-! # Zero tests and scope changes -/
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

theorem performs_test (a : 400≤M) (v : program (.zero p q u)≤M) (b : x≤M) (c : y≤M)
    (f : Performs M D e (program p) x y)
    (g : Performs M D' e (program (if y=0 then q else u)) x z) :
    Performs M (max D D'+12) e (program (.zero p q u)) x z := by
  intro s H l r j
  obtain ⟨_,i,k⟩ := triple (p:=p) (q:=q) (u:=u) (i:=3) v
  have h := (((l.cons b).cons k).cons i).mark (i:=11) a (by decide)
  refine Walk.join (.one on_test (l.cons v) r b (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (f _ H h r (by simp only [List.length_cons];omega)) ?_
  apply Walk.join _ (g _ H l r (by omega))
  by_cases w : y=0
  · subst y
    rw [if_pos rfl]
    exact .one on_choose_yes h r c (by simp only [List.length_cons];omega)
  rw [if_neg w]
  exact .one (on_choose_no w) h r c (by simp only [List.length_cons];omega)

theorem performs_outer (a : 400≤M) (v : program (.outer p)≤M) (b : x≤M) (c : z≤M)
    (f : ∀ t, Binds M D E.tail t → Performs M D' t (program p) x z)
    (g : Binds M D E e) :
    Performs M (D'+12) e (program (.outer p)) x z := by
  intro s H l r j
  cases g with
  | nil =>
    refine Walk.join (.one on_outer_empty (l.cons v) r b
      (by simp only [List.length_cons];omega)) ?_
    exact f [] .nil _ H l r (by omega)
  | more old _ =>
    have t := r
    simp only [low_cons] at t
    obtain ⟨h₀,h₁,h₂,h⟩ := t
    have i := (((l.cons h₂).cons h₁).cons h₀).mark (i:=16) a (by decide)
    refine Walk.join (.one on_outer_bound (l.cons v) r b
      (by simp only [List.length_cons] at j ⊢;omega)) ?_
    refine Walk.join (f _ old _ H i h (by simp only [List.length_cons] at *;omega)) ?_
    exact .one on_restore i h c (by simp only [List.length_cons] at *;omega)

end Bit

end WilliamsSSE.Paper.Machine
end
