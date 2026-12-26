import Paper.Lengths
import Paper.Wire

/-!
# The conditional conclusions as bounds for families of experiments

The data include a tape distribution for the initial state. The pad test
is allowed its nonuniform choice of a slot. The proof first chooses that
slot, then a prefix for the one-bit test. Neither choice depends on the
new sample presented to the test. All bounds on advantages are unconditional.
-/

set_option autoImplicit false

namespace SSEID.Protocol

open Codec Binding Game Stretch Rates Filter
noncomputable section
open scoped Classical

variable {p : Params} {A : Type}

theorem Plan.real_test (V : Plan p A) (P : Public p) (G : Generator p)
    (x : Share p) (T : A → ℚ) (hT : test T) (n : ℕ) :
    test (V.real P G x T n) := by
  induction n with
  | zero => exact hT
  | succ n ih =>
    intro a
    simp only [real]
    cases V.step a with
    | inl b => exact ih _
    | inr v => exact v.real_range P G _ _ ih

abbrev BitGen (p : Params) := Vec p.tau → Vec (p.tau+1)
abbrev Single (p : Params) := Vec (p.tau+1) → ℚ

/-- A real or simulated run includes a random tape, a verifier state,
a test of the full retained view and a payoff for simulator failure. -/
structure Learning (p : Params) where
  A : Type
  R : Type
  [state : Fintype A]
  [tape : Fintype R]
  [inh : Nonempty R]
  P : Public p
  z : Factors p.d p.h
  valid : statement p P z
  V : Plan p A
  init : R → A
  T : A → ℚ
  hT : test T
  fail : ℚ
  hf : 0 ≤ fail ∧ fail ≤ 1

attribute [instance] Learning.state Learning.tape Learning.inh

namespace Learning

variable (E : Learning p) (G : Generator p) (s : ℕ)
def x : Share p := encode p E.z E.valid.2.1

def diff :=
  |avg (fun u => E.V.real E.P G E.x E.T (s*p.rounds) (E.init u)) -
    avg (fun u => E.V.simulated E.P G E.T E.fail p.rounds (s*p.rounds) (E.init u))|

def error : ℚ := E.V.epsilon E.P G E.x E.T E.fail p.rounds (s*p.rounds)

theorem bound :
    E.diff G s ≤ s * (p.rounds : ℚ) * (3/4 : ℚ) ^ p.rounds +
      2*s*(p.rounds : ℚ)^2*E.error G s :=
  avg_gap fun u => E.V.simulation_gap E.P G E.x (encode_zero E.valid)
    E.T E.hT E.fail E.hf s (E.init u)

abbrev Advice := Option (Plan.Slot E.A (s*p.rounds) p.rounds)

def localTest (a : E.Advice s) : Pad p → ℚ :=
  match a with
  | none => fun _ => 0
  | some b => E.V.slotTest E.P G E.x E.T E.fail p.rounds (s*p.rounds) b

theorem choose_slot :
    ∃ a : E.Advice s, test (E.localTest G s a) ∧
      E.error G s = advantage G (E.localTest G s a) := by
  rcases E.V.epsilon_cases E.P G E.x E.T E.fail p.rounds (s*p.rounds) with h|⟨b,h⟩
  · refine ⟨none,fun _ => ⟨le_rfl,zero_le_one⟩,?_⟩
    simp [error,h,localTest,advantage,avg_const]
  · exact ⟨some b,E.V.slot_test E.P G E.x E.T E.hT E.fail E.hf _ _ b,h.symm⟩

end Learning

/-- The final prover need not match the honest participant. -/
structure Attempt (p : Params) where
  A : Type
  R : Type
  [state : Fintype A]
  [tape : Fintype R]
  [inh : Nonempty R]
  C : Adversary p A
  init : Public p → R → A

attribute [instance] Attempt.state Attempt.tape Attempt.inh

namespace Attempt

variable (E : Attempt p) (G : Generator p) (s : ℕ)
def win : ℚ := E.C.pId G s E.init
def word : ℚ := E.C.pWord G s E.init
def error : ℚ := E.C.epsilon G s

theorem nonneg : 0 ≤ E.win G s := by
  apply avg_nonneg
  intro r
  apply avg_nonneg
  intro u
  let P := Adversary.publicKey p r
  exact ((E.C.train P).real_test P G (Adversary.secret p r) _
    ((E.C.finalStage P).session_test P G _) _ (E.init P u)).1

theorem bound :
    E.win G s ≤ E.word G s + activeError p s (E.error G s) :=
  E.C.active_bound G s E.init

abbrev Advice := Option (Enrollment.Seed p × Plan.Slot E.A (s*p.rounds) p.rounds)

def localTest (a : E.Advice s) : Pad p → ℚ :=
  match a with
  | none => fun _ => 0
  | some (r,b) =>
      let P := Adversary.publicKey p r
      (E.C.train P).slotTest P G (Adversary.secret p r)
        (E.C.finalTest G P) 0 p.rounds (s*p.rounds) b

theorem choose_slot :
    ∃ a : E.Advice s, test (E.localTest G s a) ∧
      E.error G s = advantage G (E.localTest G s a) := by
  rcases E.C.epsilon_attained G s with h|⟨r,b,ht,he⟩
  · refine ⟨none,fun _ => ⟨le_rfl,zero_le_one⟩,?_⟩
    simp [error,h,localTest,advantage,avg_const]
  · exact ⟨some (r,b),ht,he.symm⟩

end Attempt

end
end SSEID.Protocol
