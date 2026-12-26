import Paper.ExtractionTape

/-!
# Composing the two finite stages

The entire public-input procedure is deterministic once its tape is
fixed. In particular, the enrollment seed is an argument to the outer
expectation only. The quantification over uniformly sampled tapes is
independent of that seed.
-/

set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol
open Game Binding Codec
open scoped Classical
variable {p : Params} {A R : Type}

abbrev TrainingTape (p : Params) (s : ℕ) := Fin (s*p.rounds) → Batch p p.rounds
abbrev RealTape (p : Params) (s : ℕ) := Fin (s*p.rounds) → Coins p
abbrev WordTape (p : Params) (s : ℕ) (R : Type) :=
  R × TrainingTape p s × FinalTape p p.rounds
abbrev LiveTape (p : Params) (s : ℕ) (R : Type) :=
  R × RealTape p s × FinalTape p p.rounds

namespace Adversary
variable (C : Adversary p A) (G : Generator p) (s : ℕ) (init : Public p → R → A)

def wordProcedure (P : Public p) (t : WordTape p s R) : Answer p :=
  ((C.train P).learn P G p.rounds (s*p.rounds) t.2.1 (init P t.1)).bind fun a =>
    (C.finalStage P).extractWord P G p.rounds a t.2.2

def live (P : Public p) (x : Share p) (t : LiveTape p s R) : Bool :=
  let a := (C.train P).interact P G x (s*p.rounds) t.2.1 (init P t.1)
  (C.finalStage P).finalCheck P G p.rounds a t.2.2

variable [Fintype R]

theorem word_law (P : Public p) :
    avg (fun t => hit (output P (C.wordProcedure G s init P t))) =
      avg (fun r => C.wordSuccess G s P (init P r)) := by
  rw [avg_pair]
  apply avg_congr
  intro r
  rw [avg_pair,wordSuccess, ← Plan.learn_law]
  apply avg_congr
  intro t
  simp only [wordProcedure,← result_eq]
  cases (C.train P).learn P G p.rounds (s*p.rounds) t (init P r) with
  | none => exact avg_const _
  | some a => exact (C.finalStage P).extract_law P G p.rounds a

theorem live_law (P : Public p) (x : Share p) :
    avg (fun t => hit (C.live G s init P x t = true)) =
      avg (fun r => C.realSuccess G s P x (init P r)) := by
  rw [avg_pair]
  apply avg_congr
  intro r
  rw [avg_pair,realSuccess, ← Plan.interact_law]
  apply avg_congr
  intro t
  exact (C.finalStage P).final_law P G p.rounds
    ((C.train P).interact P G x (s*p.rounds) t (init P r))

def publicSuccess (p : Params) {R : Type} [Fintype R] (f : Public p → R → Answer p) :=
  avg fun r : Enrollment.Seed p => avg (fun t =>
    hit (output (publicKey p r) (f (publicKey p r) t)))

theorem public_law :
    publicSuccess p (C.wordProcedure G s init) = C.pWord G s init :=
  avg_congr fun _ => C.word_law G s init _

variable [Fintype A] [Nonempty R]

theorem public_bound :
    avg (fun r : Enrollment.Seed p => avg (fun t =>
      hit (C.live G s init (publicKey p r) (secret p r) t = true))) ≤
      publicSuccess p (C.wordProcedure G s init) + activeError p s (C.epsilon G s) := by
  simp only [C.live_law, C.public_law]
  exact C.active_bound G s init

end Adversary

namespace Learning
variable (E : Learning p) (G : Generator p) (s : ℕ)

def simulate (t : E.R × TrainingTape p s) :=
  E.V.learn E.P G p.rounds (s*p.rounds) t.2 (E.init t.1)
def real (t : E.R × RealTape p s) :=
  E.V.interact E.P G E.x (s*p.rounds) t.2 (E.init t.1)

theorem diff_law :
    |avg (fun t => E.T (E.real G s t)) -
      avg (fun t => payoff E.T E.fail (E.simulate G s t))| = E.diff G s := by
  rw [avg_pair,avg_pair (B := TrainingTape p s)]
  simp only [real,simulate,Plan.learn_law,Plan.interact_law,diff]

end Learning
end SSEID.Protocol
end
