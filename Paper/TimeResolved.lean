import Paper.TimeEulerApprox

/-! # Natural-order elimination on a single nonnegative matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open WilliamsSSE.Signed (Mat)
open Williams.Rounding.Hub (Valid)
open Williams WilliamsSSE.Bridge Williams.Rounding Williams.Crossing Williams.PositiveDelay
open Williams.Restriction.Truncation Matrix Finset
open Transport
open WilliamsSSE.Paper.Scan (Board through through_succ)
variable {N m k : ℕ} {E : Mat m m}

def pending (m k : ℕ) := (List.finRange m).drop k

theorem pending_next (i : Fin m) :
    pending m i.val = i :: pending m (i.val+1) := by
  rw [pending,List.drop_eq_getElem_cons (by simp),List.getElem_finRange]
  rfl

theorem pending_nodup (i : Fin m) :
    i ∉ pending m (i.val+1) ∧ (pending m (i.val+1)).Nodup := by
  rw [← List.nodup_cons,← pending_next]
  exact (List.nodup_finRange m).drop

def initialBoard (N : ℕ) (E : Mat m m) : Board m N :=
  ⟨fun i j => reduce N (Bridge.turn (ints E) i j), fun _ => 0,fun _ => 0,0⟩

theorem pending_form (h : 0<N) (E : Mat m m) (t : k ≤ m) :
    ∃ P : Matrix (Fin m) (Fin m) Bridge.Z,
      Valid (castM P) ∧ resolved N (ints E) = Transport.diag N (pending m k) P ∧
      ∀ i ∈ pending m k, ∀ j ∈ pending m k,
        reduce N (P i j) = (through (initialBoard N E) k).a i j := by
  induction k with
  | zero =>
    exact ⟨_,legal_linear E,by rw [resolved,pending,List.drop_zero],fun _ _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨P,c,b,w⟩ := ih (by omega)
    let p : Fin m := ⟨k,t⟩
    have e : pending m k = p :: pending m (k+1) := pending_next p
    rw [e,Transport.diag] at b
    rw [e] at w
    obtain ⟨u,v⟩ := pending_nodup p
    have d := normal_step c h ⟨Fin.val,Fin.val_injective⟩ 0 u v
    refine ⟨_,d.1,b,?_⟩
    intro i r j s
    have a := List.mem_cons_of_mem p r
    have f := List.mem_cons_of_mem p s
    have z := List.mem_cons_self (a:=p) (l:=pending m (k+1))
    rw [separate_inner h c u r s,w i a j f,w i a p z,w p z p z,w p z j f,through_succ _ t]
    rfl

theorem resolved_diag (h : 0<N) (E : Mat m m) (i : Fin m) :
    reduce N (resolved N (ints E) i i) =
      (through (initialBoard N E) i.val).a i i := by
  obtain ⟨P,_,b,w⟩ := pending_form h E i.isLt.le
  have t := (pending_nodup i).1
  rw [b,pending_next,Transport.diag,diag_outside t,pivot_fixed t]
  rw [pending_next] at w
  exact w i (by simp) i (by simp)

end WilliamsSSE.Paper.Fast
end
