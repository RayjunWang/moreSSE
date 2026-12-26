import Paper.ReplyCircuit

/-!
# Two scans of the final challenge tape

The acceptance circuit tracks an optional state. The extraction circuit
stops on first coverage, retaining the proposed word. A failed main
branch without a proposal keeps an empty answer for the rest of the tape.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Protocol
open scoped Classical
variable {p : Params} {A : Type} (C : Prover p A) (P : Public p)
variable (G : Generator p) (D : VerifierString p)

abbrev Track (p : Params) (A : Type) := Option A × Answer p

def mainNext (e : Fin 4) (a : A) := (C.accepted P G D a e).map Prod.snd
def checkNext (e : Fin 4) (a : Option A) := a.bind (mainNext C P G D e)
def searchNext (e : Fin 4) (y : Track p A) : Track p A :=
  y.1.elim y fun a =>
    if covers (C.passes P G D a) then (none,some (proposal P G D C a))
    else (mainNext C P G D e a,none)

theorem skipped (j : ℕ) (t : Fin j → Fin 4) :
    scan (checkNext C P G D) 0 j t none = none := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [scan_succ]
    exact ih _

theorem retained (j : ℕ) (t : Fin j → Fin 4) (w : Answer p) :
    scan (searchNext C P G D) 0 j t (none,w) = (none,w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [scan_succ]
    exact ih _

theorem check_law (j : ℕ) (t : Fin j → Fin 4) (a : A) :
    (scan (checkNext C P G D) 0 j t (some a)).isSome = C.finish P G D j t a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [scan_succ,Prover.finish]
    change (scan _ _ _ _ (mainNext C P G D (t 0) a)).isSome = _
    unfold mainNext
    cases C.accepted P G D a (t 0) with
    | none =>
      simp only [Option.map_none,skipped]
      rfl
    | some y => exact ih _ y.2

theorem search_law (j : ℕ) (t : Fin j → Fin 4) (a : A) :
    (scan (searchNext C P G D) 0 j t (some a,none)).2 = C.obtainWord P G D j t a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [scan_succ,Prover.obtainWord]
    have hstep : searchNext C P G D (t 0) (some a,none) =
        if covers (C.passes P G D a) then (none,some (proposal P G D C a))
        else (mainNext C P G D (t 0) a,none) := rfl
    rw [hstep]
    by_cases h : covers (C.passes P G D a)
    · rw [if_pos h,dif_pos h,retained,proposal_eq _ _ _ _ _ h]
    · rw [if_neg h,dif_neg h,mainNext]
      cases C.accepted P G D a (t 0) with
      | none => rw [Option.map_none,retained]
      | some y => exact ih _ y.2

end SSEID.Circuit
end
