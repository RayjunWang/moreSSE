import Paper.FramedOrdering

/-!
# No future input reopens the same round
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable (p : Params) (P : Public p) (G : Generator p) (x : Share p)

def Past (i : ℕ) : State p → Prop
  | .initial => False
  | .ready _ j => i < j
  | .pending _ j _ => i < j
  | .closed => True

theorem past_after (D : VerifierString p) (i j : ℕ) (h : i ≤ j) :
    Past p i (after p D j) := by
  unfold after
  split
  · exact Nat.lt_succ_of_le h
  · trivial

theorem advance {s : State p} {i : ℕ} (h : Past p i s) (a : Event p) :
    Past p i (step p P G x s a).1 := by
  cases s with
  | initial => contradiction
  | closed => rw [terminal]; trivial
  | ready D j =>
    cases a <;> try trivial
    rw [step]
    split
    · exact h
    · trivial
  | pending D j t =>
    cases a <;> try trivial
    rename_i k v
    rw [step]
    split
    · cases parse challenge v with
      | none => trivial
      | some e => exact past_after p D i j (Nat.le_of_lt h)
    · trivial

def follow (s : State p) (l : List (Event p)) : State p :=
  l.foldl (fun r u => (step p P G x r u).1) s

theorem later (l : List (Event p)) {i : ℕ} {s : State p} (h : Past p i s) :
    Past p i (follow p P G x s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih => exact ih (advance p P G x h a)

end SSEID.Protocol.Wire.Framed
end
