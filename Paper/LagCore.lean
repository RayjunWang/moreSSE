import Paper.LagHeight

/-! # Deleting the transient vertices with an explicit cost -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortLag
open Matrix Williams Williams.PositiveDelay Williams.Components
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [LinearOrder I] [LinearOrder J] [LinearOrder K]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {U : Matrix I J ℕ} {V : Matrix J I ℕ} {X : Matrix J K ℕ} {Y : Matrix K J ℕ}
  {k q m n b t : ℕ} {p : Prop}

structure Core (A : Matrix I I ℕ) (n : ℕ) where
  State : Type
  [finite : Fintype State]
  [order : LinearOrder State]
  graph : Matrix State State ℕ
  forward : Matrix I State ℕ
  back : Matrix State I ℕ
  time : ℕ
  size : Fintype.card State ≤ n
  bound : time ≤ n
  live : Recurrent graph
  out : Action.Word A graph forward
  into : Action.Word graph A back
  pair : Lag A graph forward back time

attribute [instance] Core.finite Core.order

theorem trim (A : Matrix I I ℕ) (a : Fintype.card I ≤ n) : Nonempty (Core A n) := by
  induction n generalizing I with
  | zero =>
    have t : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero a)
    exact ⟨⟨I,A,1,1,0,a,le_rfl,fun x => isEmptyElim x,.skip _,.skip _,
      ⟨by simp,by simp,by simp,by simp⟩⟩⟩
  | succ n ih =>
    by_cases h : Recurrent A
    · exact ⟨⟨I,A,1,1,0,a,Nat.zero_le _,h,.skip _,.skip _,
        ⟨by simp,by simp,by simp,by simp⟩⟩⟩
    unfold Components.Recurrent at h
    obtain ⟨t,p⟩ := not_forall.mp h
    obtain ⟨R,S,u⟩ := delete_one p
    have lt : Fintype.card (Others t)<Fintype.card I :=
      Fintype.card_subtype_lt (p:=fun x => x≠t) (x:=t) (by simp)
    obtain ⟨d⟩ := ih (S*R) (by omega)
    have l : Action.Word A (S*R) R := .step _ _ u rfl
    have r : Action.Word (S*R) A S := .step _ _ rfl u
    have e : Lag A (S*R) R S 1 :=
      ⟨l.comm,r.comm,by rw [pow_one,u],by rw [pow_one]⟩
    exact ⟨⟨d.State,d.graph,R*d.forward,d.back*S,d.time+1,Nat.le_succ_of_le d.size,
      Nat.succ_le_succ d.bound,d.live,l.join d.out,d.into.join r,Actions.compose e d.pair⟩⟩

end WilliamsSSE.Paper.ShortLag
end
