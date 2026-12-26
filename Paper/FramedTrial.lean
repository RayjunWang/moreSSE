import Paper.FramedBoundary

/-!
# Guessing a challenge in the framed experiment
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable {A : Type} {p : Params} (V : Peer p A)
variable (P : Public p) (G : Generator p)
/-- The verifier can keep its full state, including its malformed
request. No opening is given on an invalid or missing request. -/
def tryOne (m : Memory p A) (D : VerifierString p) (u : Trial p) :
    Option (Memory p A) :=
  let f := simulated p P G D (position u.1) u.2
  let b := write (first p) f.1
  match readQuery m.2.1.val (V.ask m.1 m.2.1 b) with
  | none =>
    if u.1 = 0 then some (advanceSlot p m.2.1 (V.keep m.1 m.2.1 b none) none) else none
  | some e =>
    if u.1 = e then
      some (advanceSlot p m.2.1 (V.keep m.1 m.2.1 b (some (write (reply p) f.2))) (some D))
    else none

theorem try_eq (m : Memory p A) (D : VerifierString p) (u : Trial p) :
    let f := simulated p P G D (position u.1) u.2
    tryOne V P G m D u =
    if u.1 = (atRound V m D).label f.1 then some ((atRound V m D).retain f) else none := by
  dsimp only [tryOne,Node.label,Node.retain,atRound]
  split <;> rename_i h <;> simp [h,deliver]

/-- Each retry starts from exactly m. -/
def retry (m : Memory p A) (D : VerifierString p) :
    (k : ℕ) → Batch p k → Option (Memory p A)
  | 0,_ => none
  | k+1,t =>
    match tryOne V P G m D (t 0) with
    | none => retry m D k (fun i => t i.succ)
    | some a => some a

theorem retry_eq (m : Memory p A) (D : VerifierString p) (k : ℕ) (t : Batch p k) :
    retry V P G m D k t = (atRound V m D).sample P G k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [retry,try_eq,Node.sample]
    have d : (atRound V m D).D = D := rfl
    rw [d]
    by_cases e : (t 0).1 =
        (atRound V m D).label (simulated p P G D (position (t 0).1) (t 0).2).1
    · rw [if_pos e,if_pos e]
    rw [if_neg e,if_neg e]
    exact ih _

end SSEID.Protocol.Wire.Framed
end
