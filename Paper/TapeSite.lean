import Paper.TapeBank

/-! # Compiling the control-flow edges -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {Q : Type} {k m i j x y l d : ℕ}
variable {p q : Cmd} {l r : List Cmd} {s t w : List ℕ}
variable {u : Bool} {e : Peek} {P : Cmd}

structure Site (P p : Cmd) (l : List Cmd) : Prop where
  loc : labels p l ⊆ Locations P
  size : width p ≤ width P

namespace Site

theorem step (a : Site P p l) (s : List ℕ) :
    (compile P).step (pos P (p::l) s)=(dispatch P (p::l)).step (bank (width P) s) := by
  change (dispatch P (pc P (p::l)).val).step _=_
  rw [pc_val (a.loc (label_head p l))]
  rfl

theorem seq (a : Site P (.seq p q) l) : Site P p (q::l) ∧ Site P q l := by
  obtain ⟨b,c⟩ := a
  rw [labels,Finset.insert_subset_iff,Finset.union_subset_iff] at b
  rw [width,max_le_iff] at c
  exact ⟨⟨b.2.1,c.1⟩,⟨b.2.2,c.2⟩⟩

theorem branch (a : Site P (.branch i e p q) l) :
    i ≤ width P ∧ Site P p l ∧ Site P q l := by
  obtain ⟨b,c⟩ := a
  rw [labels,Finset.insert_subset_iff,Finset.union_subset_iff] at b
  rw [width,max_le_iff,max_le_iff] at c
  exact ⟨c.1,⟨b.2.1,c.2.1⟩,⟨b.2.2,c.2.2⟩⟩

theorem loop (a : Site P (.loop i e p) l) :
    i ≤ width P ∧ Site P p (.loop i e p::l) := by
  obtain ⟨b,c⟩ := a
  rw [labels,Finset.insert_subset_iff] at b
  rw [width,max_le_iff] at c
  exact ⟨c.1,b.2,c.2⟩

theorem go (a : Site P p l) (w : FitsBank P m s)
    (v : (dispatch P (p::l)).step (bank (width P) s)=some (pos P r s)) :
    Reaches (compile P) m (pos P (p::l) s) (pos P r s) :=
  .one w ((a.step s).trans v) w

theorem yes {l' : List Cmd} (a : Site P p l) (w : FitsBank P m s)
    (h : dispatch P (p::l)=.branch (index P i) e (pc P r) (pc P l'))
    (z : i ≤ width P) (u : e.eval (get s i)) :
    Reaches (compile P) m (pos P (p::l) s) (pos P r s) := by
  apply a.go w
  rw [h,Gate.step,if_pos (show e.eval (bank (width P) s (index P i)) by
    simpa only [bank,index_val z] using u)]
  rfl

theorem no {l' : List Cmd} (a : Site P p l) (w : FitsBank P m s)
    (h : dispatch P (p::l)=.branch (index P i) e (pc P l') (pc P r))
    (z : i ≤ width P) (u : e.eval (get s i) = false) :
    Reaches (compile P) m (pos P (p::l) s) (pos P r s) := by
  apply a.go w
  have v : e.eval (bank (width P) s (index P i))=false := by
    simpa only [bank,index_val z] using u
  rw [h,Gate.step,v,if_neg (by decide : ¬ false=true)]
  rfl

end Site

end Bit

end WilliamsSSE.Paper.Machine
end
