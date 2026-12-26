import Paper.StackRecursion

/-! # Entering and leaving a procedure -/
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

theorem performs_table (a : 400≤M) (v : program (.table p q u)≤M)
    (b : x≤M) (c : d≤M) (w : i≤M) (y' : y≤M)
    (f : Performs M D e (program p) x d)
    (g : Performs M D e (program q) x i)
    (z : Performs M D (program u::x::d::e) (program u) (pair x (pair d i)) y) :
    Performs M (D+12) e (program (.table p q u)) x y := by
  intro s H r k j
  obtain ⟨_,hq,hu⟩ := triple (p:=p) (q:=q) (u:=u) (i:=8) v
  have t := (((r.cons b).cons hu).cons hq).mark (i:=17) a (by decide)
  have h := (((r.cons c).cons b).cons hu).mark (i:=18) a (by decide)
  have l := r.mark (i:=19) a (by decide)
  have scope := ((k.cons c).cons b).cons hu
  refine Walk.join (.one on_table (r.cons v) k b (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (f _ H t k (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (.one on_seek t k c (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (g _ H h k (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (.one on_enter h k w (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (z _ H l scope (by simp only [List.length_cons];omega)) ?_
  exact .one on_leave l scope y' (by simp only [List.length_cons];omega)

theorem performs_ask (a : 400≤M) (v : program (.ask p)≤M)
    (b : x≤M) (f : Performs M D e (program p) x i) (g : Performs M D' e (mark 14) i y) :
    Performs M (max D D'+12) e (program (.ask p)) x y := by
  intro s H l r u
  have j := l.mark (i:=14) a (by decide)
  refine Walk.join (.one on_ask (l.cons v) r b (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (f _ H j r (by simp only [List.length_cons];omega)) ?_
  exact g _ H l r (by omega)

end Bit

end WilliamsSSE.Paper.Machine
end
