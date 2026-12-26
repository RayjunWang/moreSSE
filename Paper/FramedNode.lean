import Paper.FramedQueries

/-!
# The real verifier node includes the silent abort outcome
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable {A : Type} {p : Params} (V : Peer p A)
variable (P : Public p) (G : Generator p) (x : Share p)
def atRound (m : Memory p A) (D : VerifierString p) : Node p (Memory p A) where
  D := D
  ask q := readQuery m.2.1.val (V.ask m.1 m.2.1 (write (first p) q))
  next q t := deliver V m D (write (first p) q) t

def plan : Plan p (Memory p A) where
  step m :=
    match available V m with
    | none => .inl (idle V m)
    | some D => .inr (atRound V m D)

theorem label_agrees (m : Memory p A) (D : VerifierString p) (q : Message p) :
    (atRound V m D).label q =
    (readQuery m.2.1.val (V.ask m.1 m.2.1 (write (first p) q))).getD 0 := rfl

theorem one_round (m : Memory p A) (D : VerifierString p) (c : Coins p) :
    let a := openings p x c
    let b := write (first p) (message p P G D a)
    received V m b
      (step p P G x (.pending D m.2.1.val a) (request p (V.ask m.1 m.2.1 b))) =
    (atRound V m D).realNext P G x c := by
  dsimp only
  rw [read_out]
  simp only [Node.realNext,Node.retain,Node.label,honest,atRound]
  cases readQuery m.2.1.val
    (V.ask m.1 m.2.1 (write (first p) (message p P G D (openings p x c)))) <;> rfl

theorem tick_eq (m : Memory p A) (c : Coins p) :
    tick V P G x m c = match (plan V).step m with
      | .inl b => b
      | .inr v => v.realNext P G x c := by
  unfold tick
  rw [setup]
  simp only [plan]
  cases available V m with
  | none => rfl
  | some D =>
    dsimp only
    rw [sends]
    exact one_round V P G x m D c

end SSEID.Protocol.Wire.Framed
end
