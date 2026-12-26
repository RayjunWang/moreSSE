import Paper.Scan

/-!
# One verifier node and its capped simulation

The efficiency requirements on a node concern only the three operations
of the interactive verifier. All operations of the simulator are derived.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol
open scoped Classical

section
variable {p : Params} {A : Type} (v : Node p A) (P : Public p) (G : Generator p)

def hitStep (u : Trial p) (a : Option A) : Option A :=
  let f := simulated p P G v.D (position u.1) u.2
  a.or (if u.1 = v.label f.1 then some (v.retain f) else none)

def zeros (p : Params) : Coins p := ((0,0),0)

theorem freeze (d : Trial p) (m : ℕ) (t : Fin m → Trial p) (a : A) :
    scan (hitStep v P G) d m t (some a) = some a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [scan_succ]
    exact ih _

theorem first_match (d : Trial p) (m : ℕ) (t : Fin m → Trial p) :
    v.sample P G m t = scan (hitStep v P G) d m t none := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [scan_succ,Node.sample]
    simp only [hitStep,Option.none_or]
    split
    · exact (freeze v P G d _ _ _).symm
    · exact ih _

end

variable {A X : ℕ → Type} {p : ℕ → Params} {S T : Ports X} {Q : Ports A}
variable {N : ∀ n, X n → Node (p n) (A n)}
variable {G : ∀ n, Generator (p n)} {P : ∀ n, X n → Public (p n)}
variable {m : ℕ → ℕ}

structure ReadsNode (S : Ports X) (p : ℕ → Params) (Q : Ports A)
    (N : ∀ n, X n → Node (p n) (A n)) : Prop where
  string : Gets S (vs p) (fun n x => (N n x).D)
  ask : ∀ {T : Ports X}, Easy T S → ∀ {u : ∀ n, X n → Message (p n)},
    Gets T (msg p) u →
    Gets T (opt label) (fun n x => (N n x).ask (u n x))
  next : ∀ {T : Ports X}, Easy T S → ∀ {u : ∀ n, X n → Message (p n)}
    {y : ∀ n, X n → Option (Fin 4 × Reply (p n))},
    Gets T (msg p) u → Gets T (opt (Circuit.pair label (reply p))) y →
    Gets T Q (fun n x => (N n x).next (u n x) (y n x))

namespace ReadsNode
variable (H : ReadsNode S p Q N)
include H

theorem during (h : Easy T S) : ReadsNode T p Q N where
  string := H.string.during h
  ask e := H.ask (e.seq h)
  next e := H.next (e.seq h)

theorem keep {u : ∀ n, X n → Frame (p n)}
    (hp : Scale p) (hu : Gets S (frameCode p) u) :
    Gets S Q (fun n x => (N n x).retain (u n x)) := by
  have he := Easy.given (S:=S) (T:=S) fun _ => Set.Subset.rfl
  apply H.next he hu.fst
  apply (H.ask he hu.fst).map narrow_label (narrow_label.duo hp.narrow_reply)
  intro l hl
  exact hl.paired hu.snd

theorem askLabel {u : ∀ n, X n → Message (p n)} (hu : Gets S (msg p) u) :
    Gets S label (fun n x => (N n x).label (u n x)) :=
  (H.ask (Easy.given fun _ => Set.Subset.rfl) hu).defaulted narrow_label (fun _ => 0)

variable (C : Session S p G P (fun n x => (N n x).D))
include C

theorem visit (hq : Narrow Q) {u : ∀ n, X n → Trial (p n)} {a : ∀ n, X n → Option (A n)}
    (hu : Gets S (trial p) u) (ha : Gets S (opt Q) a) :
    Gets S (opt Q) (fun n x => hitStep (N n x) (P n x) (G n) (u n x) (a n x)) := by
  have hf := C.sim hu.snd hu.fst
  have ht := Gets.ite hq.opt (hu.fst.labelEq (H.askLabel hf.fst))
    (H.keep C.scale hf).some (Gets.fixed (fun _ => none))
  apply (Gets.ite hq.opt ha.tag ha ht).congr
  intro n x
  cases a n x <;> rfl

theorem sample (hq : Narrow Q) (hm : Poly m) {u : ∀ n, X n → Batch (p n) (m n)}
    (hu : Gets S (batch p m) u) :
    Gets S (opt Q) (fun n x => (N n x).sample (P n x) (G n) (m n) (u n x)) := by
  let d := fun n => ((0:Fin 4),zeros (p n))
  apply Gets.congr (f:=fun n x =>
    scan (hitStep (N n x) (P n x) (G n)) (d n) (m n) (u n x) none)
  · apply Gets.scanTape (fun n x => hitStep (N n x) (P n x) (G n)) hm d hu
      (Gets.fixed (fun _ => none))
    exact fun _ e _ _ hb hc => (H.during e).visit (C.during e) hq hb hc
  · exact fun _ _ => (first_match ..).symm

end ReadsNode
end SSEID.Circuit
end
