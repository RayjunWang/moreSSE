import Paper.StackDepth

/-! # The storage bound for the bounded loop instruction -/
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

theorem executes_loop (a : 400≤M) (z : 2^L≤M) (v : ℕ → ℕ)
    (f : Run (2^L) E p x d) (g : Run (2^L) E q x (v 0))
    (h : ∀ i, i<d → Run (2^L) E u (pair x (pair i (v i))) (v (i+1)))
    (r : Executes M L E p x d) (s : Executes M L E q x (v 0))
    (t : ∀ i, i<d → Executes M L E u (pair x (pair i (v i))) (v (i+1))) :
    Executes M L E (.loop p q u) x (v d) := by
  intro D e b w
  obtain ⟨hp,hq,hu⟩ := triple (i:=5) (p:=p) (q:=q) (u:=u) w
  have val (i : ℕ) (l : i≤d) : v i≤M := by
    cases i with
    | zero => exact g.out.trans z
    | succ i => exact (h i l).out.trans z
  simp only [cost,eval_add,eval_C,← Nat.add_assoc]
  exact performs_loop a w ((source f).trans z) (f.out.trans z) val
    ((r _ _ b hp).mono (by omega)) ((s _ _ b hq).mono (by omega))
    (fun i hi => (t i hi _ _ b hu).mono (by omega))

end Bit

end WilliamsSSE.Paper.Machine
end
