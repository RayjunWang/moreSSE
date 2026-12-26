import Paper.FormatBits

/-! # Rejecting a missing or zero leading digit in the first transition -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes.Language
open Polynomial
open Binary.Format (Positive)
open ShortLag (digits)
variable {Q : Type} {k n t s x : ℕ} {D : Program Q k} {p q : Frame Q k} {w : List Bool}

def lifted (p : Frame Q k) : Frame (Option Q) k :=
  ⟨some p.state,p.input,p.work⟩

def checked (D : Program Q k) : Program (Option Q) k where
  entry := none
  transition a c z :=
    if a.isSome || (c == some true) then
      (D.transition (a.getD D.entry) c z).map fun m => (some m.1,m.2)
    else none
  answer a := a.elim false D.answer

theorem lifted_step (D : Program Q k) (p : Frame Q k) :
    (checked D).step (lifted p) = (D.step p).map lifted := by
  unfold Program.step
  simp only [checked,lifted,Option.isSome_some,Bool.true_or,if_true,
    Option.getD_some]
  cases D.transition p.state p.input.head? (view p.work) <;> rfl

theorem first_step (D : Program Q k) (h : w.head? = some true) :
    (checked D).step ((checked D).start w) =
      (D.step (D.start w)).map lifted := by
  unfold Program.step
  simp only [Program.start,checked,h,Option.isSome_none,Bool.false_or,
    beq_self_eq_true,if_true,Option.getD_none]
  cases D.transition D.entry (some true) (view (fun _ => origin)) <;> rfl

theorem reject (D : Program Q k) (h : w.head? ≠ some true) :
    (checked D).step ((checked D).start w) = none := by
  simp [Program.step,Program.start,checked,h]

theorem lifted_path (u : Path D s t p q) :
    Path (checked D) s t (lifted p) (lifted q) := by
  induction u with
  | nil h => exact .nil h
  | cons a e _ ih => exact .cons a (by rw [lifted_step,e];rfl) ih

theorem initial_path (h : w.head? = some true) (a : 0 < t)
    (u : Path D s t (D.start w) q) :
    Path (checked D) s t ((checked D).start w) (lifted q) := by
  cases u with
  | nil => exact (Nat.lt_irrefl _ a).elim
  | cons g e f => exact .cons g (by rw [first_step D h,e];rfl) (lifted_path f)

end WilliamsSSE.Paper.Machine.Bit.Tapes.Language
end
