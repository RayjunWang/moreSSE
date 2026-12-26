import Paper.NodeCircuit

/-!
# Learning with an adaptive verifier

The verifier supplies its own polynomial circuits for the enable bit,
the silent transition, and the operations of a live node. The state may
include all previous messages and all randomness of the verifier.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol
open scoped Classical

section
variable {p : Params} {A : Type} (V : Plan p A) (P : Public p) (G : Generator p)
def liveNode (a : A) : Node p A :=
  match V.step a with
  | .inl b => ⟨0,fun _ => none,fun _ _ => b⟩
  | .inr v => v

def silent (a : A) : A :=
  match V.step a with
  | .inl b => b
  | .inr _ => a

def advance (cap : ℕ) (b : Batch p cap) (a : A) :=
  if (V.step a).isLeft then some (silent V a)
  else (liveNode V a).sample P G cap b

def trainStep (cap : ℕ) (b : Batch p cap) (a : Option A) : Option A :=
  a.bind (advance V P G cap b)

theorem training_scan (cap j : ℕ) (d : Batch p cap)
    (t : Fin j → Batch p cap) (a : Option A) :
    a.bind (V.learn P G cap j t) = scan (trainStep V P G cap) d j t a := by
  induction j generalizing a with
  | zero => cases a <;> rfl
  | succ j ih =>
    rw [scan_succ,← ih]
    cases a with
    | none => rfl
    | some b =>
      simp only [trainStep,Option.bind_some,advance,liveNode,silent,Plan.learn]
      cases V.step b <;> rfl

def honestStep (z : Share p) (c : Coins p) (a : A) :=
  if (V.step a).isLeft then silent V a
  else (liveNode V a).realNext P G z c

theorem interaction_scan (z : Share p) (j : ℕ) (t : Fin j → Coins p) (a : A) :
    V.interact P G z j t a = scan (honestStep V P G z) (zeros p) j t a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [scan_succ,← ih,Plan.interact]
    unfold honestStep silent liveNode
    cases V.step a <;> rfl

end

variable {A X : ℕ → Type} {p : ℕ → Params} {S T : Ports X} {Q : Ports A}
variable {V : ∀ n, X n → Plan (p n) (A n)}
variable {G : ∀ n, Generator (p n)} {P : ∀ n, X n → Public (p n)}
variable {m cap : ℕ → ℕ}

structure ReadsPlan (S : Ports X) (p : ℕ → Params) (Q : Ports A)
    (V : ∀ n, X n → Plan (p n) (A n)) : Prop where
  enable : ∀ {T : Ports X}, Easy T S → ∀ {u : ∀ n, X n → A n}, Gets T Q u →
    Test T (fun n x => ((V n x).step (u n x)).isLeft = true)
  skip : ∀ {T : Ports X}, Easy T S → ∀ {u : ∀ n, X n → A n}, Gets T Q u →
    Gets T Q (fun n x => silent (V n x) (u n x))
  node : ∀ {T : Ports X}, Easy T S → ∀ {u : ∀ n, X n → A n}, Gets T Q u →
    ReadsNode T p Q (fun n x => liveNode (V n x) (u n x))

namespace ReadsPlan
variable (H : ReadsPlan S p Q V)
include H
theorem during (h : Easy T S) : ReadsPlan T p Q V where
  enable e := H.enable (e.seq h)
  skip e := H.skip (e.seq h)
  node e := H.node (e.seq h)

theorem atNode {u : ∀ n, X n → A n} (hu : Gets S Q u) :
    ReadsNode S p Q (fun n x => liveNode (V n x) (u n x)) :=
  H.node (Easy.given fun _ => Set.Subset.rfl) hu

variable (hp : Scale p) (hG : GenSize p G) (hP : Gets S (pub p) P)
variable (hfmt : ∀ n x, format (p n) (P n x)) (hq : Narrow Q)
variable {a : ∀ n, X n → A n}

include hp hG hP hfmt hq

theorem step (hc : Poly cap) {u : ∀ n, X n → Batch (p n) (cap n)}
    (hu : Gets S (batch p cap) u) (ha : Gets S Q a) :
    Gets S (opt Q) (fun n x => advance (V n x) (P n x) (G n) (cap n) (u n x) (a n x)) := by
  have e := Easy.given (T:=S) (S:=S) fun _ => Set.Subset.rfl
  have h := H.atNode ha
  exact Gets.ite hq.opt (H.enable e ha) (H.skip e ha).some
    (h.sample ⟨hp,hG,hP,hfmt,h.string⟩ hq hc hu)

theorem learn [∀ n, Nonempty (A n)] (hc : Poly cap) (hm : Poly m)
    {u : ∀ n, X n → Fin (m n) → Batch (p n) (cap n)}
    (hu : Gets S (tape m (batch p cap)) u) (ha : Gets S Q a) :
    Gets S (opt Q) (fun n x =>
      (V n x).learn (P n x) (G n) (cap n) (m n) (u n x) (a n x)) := by
  let d := fun n (_ : Fin (cap n)) => ((0:Fin 4),zeros (p n))
  have h := Gets.scanTape (fun n x => trainStep (V n x) (P n x) (G n) (cap n))
    hm d hu ha.some
  refine Gets.congr (h ?_) (fun n x => ?_)
  · intro T e b c hb hk
    apply hk.bind hq hq
    intro y hy
    exact (H.during e).step hp hG (hP.during e) hfmt hq hc hb hy
  · exact (training_scan (V n x) (P n x) (G n) (cap n) (m n) (d n) (u n x) (some (a n x))).symm

theorem interact (hm : Poly m)
    {u : ∀ n, X n → Fin (m n) → Coins (p n)} {z : ∀ n, X n → Share (p n)}
    (hu : Gets S (tape m (coins p)) u) (ha : Gets S Q a) (hz : Gets S (share p) z) :
    Gets S Q (fun n x =>
      (V n x).interact (P n x) (G n) (z n x) (m n) (u n x) (a n x)) := by
  apply Gets.congr (f:=fun n x =>
    scan (honestStep (V n x) (P n x) (G n) (z n x)) (zeros (p n)) (m n) (u n x) (a n x))
  · apply Gets.scanTape (fun n x => honestStep (V n x) (P n x) (G n) (z n x))
      hm (fun n => zeros (p n)) hu ha
    intro T e b c hb hk
    have h := H.node e hk
    have C : Session T p G P (fun n x => (liveNode (V n x) (c n x)).D) :=
      ⟨hp,hG,hP.during e,hfmt,h.string⟩
    have hy := hz.during e
    have hl := h.askLabel (C.send (C.openThree hy hb))
    exact Gets.ite hq (H.enable e hk) (H.skip e hk) (h.keep hp (C.exchange hy hb hl))
  · exact fun _ _ => (interaction_scan ..).symm

end ReadsPlan
end SSEID.Circuit
end
