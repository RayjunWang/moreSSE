import Paper.SchurProject

/-! # The ordered lift acts by the matrix and the reciprocal pivot product -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}
open Williams.Congruence.Slots

theorem first_dot (pk : p ≠ k) (pn : p ∉ l) (kn : k ∉ l) (g : aug h (M p p)=1)
    (f : Vec (RingAt N)) (i : ℕ) :
    dot l (eliminate M p i) (project (firstWord M p k l) f)=
      dot l (M i) f-left M p i*dot l (M p) f := by
  rw [← next_dot]
  apply dot_congr
  intro j hj
  have jp : j ≠ p := fun e => pn (e ▸ hj)
  have jk : j ≠ k := fun e => kn (e ▸ hj)
  rw [first_eval pk pn g,if_neg jp,if_neg jk]

theorem restore (g : aug h (M p p)=1) (f : Vec (RingAt N)) :
    left M p i * dot (p::l) (M p) f +
      (dot l (M i) f-left M p i*dot l (M p) f)=dot (p::l) (M i) f := by
  rw [dot_cons,dot_cons,mul_add,← mul_assoc (left M p i) (M p p),left,
    mul_right (reciprocal g)]
  ring

theorem action (w : Admits h l M) (nd : l.Nodup) (kn : k ∉ l)
    (f : Vec (RingAt N)) (i : ℕ) :
    project (lift k l M) f i = if i ∈ l then dot l (M i) f
      else if i=k then inverseDet l M*f i else f i := by
  induction l generalizing M i f with
  | nil => simp [lift,inverseDet]
  | cons p l ih =>
    rw [Admits] at w
    rw [List.nodup_cons] at nd
    rw [List.mem_cons,not_or] at kn
    have pk := Ne.symm kn.1
    let z := project (firstWord M p k l) f
    have zp : z p=dot (p::l) (M p) f := by
      rw [show z=project (firstWord M p k l) f from rfl,first_eval pk nd.1 w.1,if_pos rfl]
    have g := ih w.2 nd.2 kn.2 z p
    rw [if_neg nd.1,if_neg pk,zp] at g
    rw [lift,map_mul,Equiv.Perm.mul_apply,col_apply nd.2 nd.1,map_mul,Equiv.Perm.mul_apply]
    change (if i ∈ l then left M p i * project (lift k l (eliminate M p)) z p else 0) +
      project (lift k l (eliminate M p)) z i = _
    rw [g,ih w.2 nd.2 kn.2 z i]
    by_cases e : i ∈ l
    · rw [if_pos e,if_pos e,if_pos (List.mem_cons_of_mem _ e),
        first_dot pk nd.1 kn.2 w.1,restore w.1]
    rw [if_neg e,zero_add,if_neg e]
    by_cases t : i=p
    · subst i
      rw [if_neg pk,zp,if_pos (List.mem_cons_self ..)]
    rw [if_neg (show i ∉ p::l by simp [e,t])]
    by_cases u : i=k
    · subst i
      rw [if_pos rfl,if_pos rfl,inverseDet,mul_assoc]
      unfold z
      rw [first_eval pk nd.1 w.1,if_neg t,if_pos rfl]
    rw [if_neg u,if_neg u]
    unfold z
    rw [first_eval pk nd.1 w.1,if_neg t,if_neg u]

end WilliamsSSE.Paper.SchurLift
end
