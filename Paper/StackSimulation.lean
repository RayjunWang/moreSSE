import Paper.StackBody

/-! # The execution invariant for every register instruction -/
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

theorem execution (a : 400≤M) (b : 2^L≤M) (h : Run (2^L) E p x y) :
    Executes M L E p x y := by
  induction h with
  | input z =>
    intro D e _ v s H l r j
    exact .one on_pass (l.cons v) r (z.trans b)
      (by simp only [cost,eval_C,List.length_cons] at j ⊢;omega)
  | lit z _ =>
    intro D e _ v s H l r j
    exact .one on_constant (l.cons v) r (z.trans b)
      (by simp only [cost,eval_C,List.length_cons] at j ⊢;omega)
  | @binary E x y z p q o f g w u v =>
    intro D e h i
    have j := right_bound (right_bound (show pair 2
      (pair (number o) (pair (program p) (program q)))≤M from i))
    apply (performs_binary a i ((source f).trans b) (f.out.trans b)
      (g.out.trans b) (w.trans b) (u _ _ h (left_bound j)) (v _ _ h (right_bound j))).mono
    simp only [cost,eval_add,eval_C];omega
  | @yes E x y p q u f _ j k =>
    intro D e h i
    obtain ⟨hp,hq,_⟩ := triple (i:=3) (p:=p) (q:=q) (u:=u) i
    apply (performs_test a i ((source f).trans b) (f.out.trans b)
      (j _ _ h hp) (k _ _ h hq)).mono
    simp only [cost,eval_add,eval_C];omega
  | @no E x y z p q u f w _ j k =>
    intro D e h i
    obtain ⟨hp,_,hu⟩ := triple (i:=3) (p:=p) (q:=q) (u:=u) i
    have g : Performs M (D+(cost u).eval L) e (program (if z=0 then q else u)) x y := by
      rw [if_neg w];exact k _ _ h hu
    apply (performs_test a i ((source f).trans b) (f.out.trans b) (j _ _ h hp) g).mono
    simp only [cost,eval_add,eval_C];omega
  | bind f _ j k =>
    intro D e h i
    apply (performs_bind i ((source f).trans b)
      (j _ _ h (left_bound (right_bound i))) (k _ _ h (right_bound (right_bound i)))).mono
    simp only [cost,eval_add,eval_C];omega
  | loop v f g w j k t => exact executes_loop a b v f g w j k t
  | ask f w _ j =>
    intro D e h i
    apply (performs_ask a i ((source f).trans b) (j _ _ h (right_bound i)) (h.query w)).mono
    simp only [cost,eval_add,eval_C];omega
  | outer f j =>
    intro D e h i
    simp only [cost,eval_add,eval_C,← Nat.add_assoc]
    exact performs_outer a i ((source f).trans b) (f.out.trans b)
      (fun t r => j _ t r (right_bound i)) h
  | table T emp f g cap w out j k l => exact executes_table a b emp f g cap w out j k l

theorem closed (a : 400≤M) (b : 2^L≤M) (c : program p≤M)
    (h : Run (2^L) [] p x y) :
    Walk M ((cost p).eval L)
      (picture [program p] [] x) (picture [] [] y) :=
  execution a b h 0 [] .nil c [] _ low_nil low_nil (by simp)

end Bit

end WilliamsSSE.Paper.Machine
end
