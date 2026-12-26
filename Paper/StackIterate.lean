import Paper.StackTest

/-! # Counter and accumulator space independent of iteration count -/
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

theorem performs_loop (a : 400≤M) (v : program (.loop p q u)≤M)
    (b : x≤M) (c : d≤M) {values : ℕ → ℕ} (h : ∀ i, i≤d → values i≤M)
    (f : Performs M D e (program p) x d)
    (g : Performs M D e (program q) x (values 0))
    (z : ∀ i, i<d → Performs M D e (program u)
      (pair x (pair i (values i))) (values (i+1))) :
    Performs M (D+12) e (program (.loop p q u)) x (values d) := by
  intro s H r k j
  obtain ⟨_,hq,hu⟩ := triple (p:=p) (q:=q) (u:=u) (i:=5) v
  have t := (((r.cons b).cons hu).cons hq).mark (i:=12) a (by decide)
  have o (i : ℕ) (hi : i≤d) : Low M (mark 13::program u::x::d::i::s) :=
    ((((r.cons (hi.trans c)).cons c).cons b).cons hu).mark a (by decide)
  refine Walk.join (.one on_loop (r.cons v) k b (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (f _ H t k (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (.one on_seed t k c (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (g _ H (o 0 (Nat.zero_le _)) k (by simp only [List.length_cons];omega)) ?_
  suffices ∀ r' i : ℕ, r'+i=d →
      Walk M H (picture (mark 13::program u::x::d::i::s) e (values i))
        (picture s e (values d)) from this d 0 rfl
  intro r'
  induction r' with
  | zero =>
    intro i hi
    rw [show i=d by omega]
    exact .one on_repeat_end (o d le_rfl) k (h d le_rfl)
      (by simp only [List.length_cons];omega)
  | succ r' ih =>
    intro i hi
    have w : i<d := by omega
    refine Walk.join (.one (on_repeat_more w) (o i w.le) k (h i w.le)
      (by simp only [List.length_cons];omega)) ?_
    exact .join (z i w _ H (o (i+1) w) k (by simp only [List.length_cons];omega))
      (ih _ (by omega))

end Bit

end WilliamsSSE.Paper.Machine
end
