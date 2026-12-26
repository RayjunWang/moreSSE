import Paper.PlanCircuit

/-!
# Reading the prover and checking all immediate replies

The prover need only supply efficient circuits for its start, send and
answer functions. Acceptance is decided by the protocol circuit. The
four tests reuse exactly the same pre-response prover state.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol
open scoped Classical

section
variable {p : Params} {A : Type} (P : Public p) (G : Generator p)
variable (D : VerifierString p) (C : Prover p A) (a : A)

def validate (e : Fin 4) (u : Option (Message p)) (v : Option (Reply p × A)) :=
  u.elim none fun m => v.elim none fun t =>
    if checks p P G D m (position e) t.1 then some t else none

theorem validate_eq (e : Fin 4) :
    validate P G D e (C.send a) (C.answer a e) = C.accepted P G D a e := by
  unfold validate Prover.accepted
  cases C.send a <;> cases C.answer a e <;> rfl

def replyD (e : Fin 4) :=
  ((C.accepted P G D a e).map Prod.fst).getD 0

def proposal :=
  recover p (replyD P G D C a (C.zeroBranch P G D a))
    (replyD P G D C a 1) (replyD P G D C a 2)

theorem replyD_eq (e : Fin 4) (h : C.passes P G D a e = true) :
    replyD P G D C a e = ((C.accepted P G D a e).get h).1 := by
  have hd (y : Option (Reply p × A)) (hy : y.isSome = true) :
      (y.map Prod.fst).getD 0 = (y.get hy).1 := by
    cases y <;> first | rfl | contradiction
  exact hd _ h

theorem proposal_eq (h : covers (C.passes P G D a)) :
    proposal P G D C a = C.candidate P G D a h := by
  unfold proposal
  rw [replyD_eq _ _ _ _ _ _ (C.zero_ok P G D a h),
    replyD_eq _ _ _ _ _ _ h.2.1,replyD_eq _ _ _ _ _ _ h.2.2]
  rfl
end

variable {A X : ℕ → Type} {p : ℕ → Params} {S T : Ports X} {Q : Ports A}
variable {C : ∀ n, X n → Prover (p n) (A n)}
variable {G : ∀ n, Generator (p n)} {P : ∀ n, X n → Public (p n)}
variable {D : ∀ n, X n → VerifierString (p n)}

structure ReadsProver (S : Ports X) (p : ℕ → Params) (Q : Ports A)
    (C : ∀ n, X n → Prover (p n) (A n)) : Prop where
  start : ∀ {T : Ports X}, Easy T S → ∀ {u : ∀ n, X n → A n}
    {d : ∀ n, X n → VerifierString (p n)}, Gets T (vs p) d → Gets T Q u →
    Gets T Q (fun n x => (C n x).start (d n x) (u n x))
  send : ∀ {T : Ports X}, Easy T S → ∀ {u : ∀ n, X n → A n}, Gets T Q u →
    Gets T (opt (msg p)) (fun n x => (C n x).send (u n x))
  answer : ∀ {T : Ports X}, Easy T S → ∀ {u : ∀ n, X n → A n}
    {e : ∀ n, X n → Fin 4}, Gets T Q u → Gets T label e →
    Gets T (opt (Circuit.pair (reply p) Q)) (fun n x => (C n x).answer (u n x) (e n x))

namespace ReadsProver
variable (H : ReadsProver S p Q C)
include H
theorem during (h : Easy T S) : ReadsProver T p Q C where
  start e := H.start (e.seq h)
  send e := H.send (e.seq h)
  answer e := H.answer (e.seq h)

variable [∀ n, Nonempty (A n)]
variable (V : Session S p G P D) (hq : Narrow Q)
variable {a : ∀ n, X n → A n} {l : ∀ n, X n → Fin 4}

include V hq

theorem acceptedAt (ha : Gets S Q a) (i : Fin 4) :
    Gets S (opt (Circuit.pair (reply p) Q))
      (fun n x => (C n x).accepted (P n x) (G n) (D n x) (a n x) i) := by
  have e := Easy.given (S:=S) (T:=S) fun _ => Set.Subset.rfl
  have hw := V.scale.narrow_reply.duo hq
  have hb := H.answer e ha (Gets.fixed (fun _ => i))
  simp only [← validate_eq,validate]
  apply (H.send e ha).casesOpt V.scale.narrow_msg hw.opt (Gets.fixed _)
  intro m hm
  apply hb.casesOpt hw hw.opt (Gets.fixed _)
  intro u hu
  exact Gets.ite hw.opt (V.verify hm hu.fst (fun _ => position i)) hu.some (Gets.fixed _)

theorem accepted (ha : Gets S Q a) (hl : Gets S label l) :
    Gets S (opt (Circuit.pair (reply p) Q))
      (fun n x => (C n x).accepted (P n x) (G n) (D n x) (a n x) (l n x)) :=
  Gets.routed (f:=fun n x i => (C n x).accepted (P n x) (G n) (D n x) (a n x) i)
    (V.scale.narrow_reply.duo hq).opt hl (H.acceptedAt V hq ha)

theorem passed (ha : Gets S Q a) (i : Fin 4) :
    Test S (fun n x => (C n x).passes (P n x) (G n) (D n x) (a n x) i = true) :=
  (H.acceptedAt V hq ha i).tag

theorem covered (ha : Gets S Q a) :
    Test S (fun n x => covers ((C n x).passes (P n x) (G n) (D n x) (a n x))) :=
  ((H.passed V hq ha 0).or (H.passed V hq ha 3)).and
    ((H.passed V hq ha 1).and (H.passed V hq ha 2))

theorem branchZero (ha : Gets S Q a) :
    Gets S label (fun n x => (C n x).zeroBranch (P n x) (G n) (D n x) (a n x)) :=
  Gets.ite narrow_label (H.passed V hq ha 0) (Gets.fixed _) (Gets.fixed _)

theorem readReply (ha : Gets S Q a) (hl : Gets S label l) :
    Gets S (reply p) (fun n x => replyD (P n x) (G n) (D n x) (C n x) (a n x) (l n x)) := by
  apply Gets.defaulted V.scale.narrow_reply
  apply (H.accepted V hq ha hl).map (V.scale.narrow_reply.duo hq) V.scale.narrow_reply
  exact fun _ h => h.fst

theorem propose {v : ℕ → ℕ} (hv : Poly v) (ha : Gets S Q a) :
    Gets S (factors p v) (fun n x => proposal (P n x) (G n) (D n x) (C n x) (a n x)) := by
  have h := H.readReply V hq ha (H.branchZero V hq ha)
  have j := H.readReply V hq ha (Gets.fixed (fun _ => 1))
  have k := H.readReply V hq ha (Gets.fixed (fun _ => 2))
  exact ((h.fst.fst.fst.plus V.scale.w V.scale.index j.fst.fst.fst).plus
    V.scale.w V.scale.index k.fst.fst.fst).decoded V.scale hv

end ReadsProver
end SSEID.Circuit
end
