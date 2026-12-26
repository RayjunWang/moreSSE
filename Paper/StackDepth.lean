import Paper.StackCall

/-! # Polynomial space for nested table queries -/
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

def Executes (M L : ℕ) (E : Env) (p : Term) (x y : ℕ) : Prop :=
  ∀ D e, Binds M D E e → program p≤M →
    Performs M (D+(cost p).eval L) e (program p) x y

theorem executes_table {T : ℕ → Cells} (a : 400≤M) (z : 2^L≤M)
    (emp : ∀ i y, ¬T 0 i y)
    (f : Run (2^L) E p x d) (g : Run (2^L) E q x i) (cap : 2^d≤2^L)
    (h : ∀ j, j≤d → ∀ i y, T (j+1) i y →
      Run (2^L) (T j::E) u (pair x (pair j i)) y)
    (out : T (d+1) i y)
    (r : Executes M L E p x d) (s : Executes M L E q x i)
    (t : ∀ j, j≤d → ∀ i y, T (j+1) i y →
      Executes M L (T j::E) u (pair x (pair j i)) y) :
    Executes M L E (.table p q u) x y := by
  intro D e b v
  obtain ⟨hp,hq,hu⟩ := triple (i:=8) (p:=p) (q:=q) (u:=u) v
  have entry (j : ℕ) (w : j≤d) (i y : ℕ) (l : T (j+1) i y) : i≤M ∧ y≤M := by
    have va := h _ w i y l
    exact ⟨(right_bound (right_bound (source va))).trans z,va.out.trans z⟩
  have table := tables (x:=x) (u:=u) (D':=(cost u).eval L) a b emp entry
    (fun j w i y o c B => t j w i y o c _ B hu) d le_rfl
  have call := t d le_rfl _ _ out _ _ table hu
  have val := (entry d le_rfl _ _ out).2
  have size := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cap
  have room := Nat.mul_le_mul_right ((cost u).eval L + 12) (Nat.succ_le_succ size)
  rw [Nat.succ_mul,Nat.succ_eq_add_one L] at room
  simp only [cost,eval_add,eval_mul,eval_X,eval_one,eval_C,← Nat.add_assoc]
  exact performs_table a v ((source f).trans z) (f.out.trans z) (g.out.trans z) val
    ((r _ _ b hp).mono (by omega)) ((s _ _ b hq).mono (by omega)) (call.mono (by omega))

end Bit

end WilliamsSSE.Paper.Machine
end
