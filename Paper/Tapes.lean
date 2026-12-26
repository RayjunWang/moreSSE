import Paper.Reduction
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Explicit finite random tapes for the learning experiment

All unused coins may be generated at the outset. A failed trial restarts
from the same node. Only a matching trial changes the verifier state.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID
open Game

theorem Game.tape_mean {B : Type} [Fintype B] (n : ℕ) (f : (Fin (n+1) → B) → ℚ) :
    avg f = avg (fun b : B => avg (fun t : Fin n → B => f (Fin.cons b t))) := by
  let e := (Fin.consEquiv (fun _ : Fin (n+1) => B))
  exact (avg_equiv e (fun a => f (Fin.cons a.1 a.2)) f (fun _ => rfl)).symm.trans
    (avg_pair _)

def payoff {A : Type} (T : A → ℚ) (fail : ℚ) : Option A → ℚ
  | none => fail
  | some a => T a

theorem payoff_bind {A B : Type} (T : B → ℚ) (fail : ℚ)
    (a : Option A) (f : A → Option B) :
    payoff T fail (a.bind f) = payoff (fun x => payoff T fail (f x)) fail a := by
  cases a <;> rfl

namespace Protocol
open Codec Binding
open scoped Classical
variable {A : Type} {p : Params}
abbrev Trial (p : Params) := Fin 4 × Coins p
abbrev Batch (p : Params) (cap : ℕ) := Fin cap → Trial p

namespace Node

variable (v : Node p A) (P : Public p) (G : Generator p)

/-- The cap and raw guesses are explicit. No witness is passed to the sampler. -/
def sample : (cap : ℕ) → Batch p cap → Option A
  | 0, _ => none
  | j+1, t =>
    let f := simulated p P G v.D (position (t 0).1) (t 0).2
    if (t 0).1 = v.label f.1 then some (v.retain f)
    else sample j (fun i => t i.succ)

theorem sample_law (T : A → ℚ) (fail : ℚ) (cap : ℕ) :
    avg (fun t => payoff T fail (v.sample P G cap t)) = v.simulate P G T fail cap := by
  induction cap with
  | zero => simp [sample,payoff,simulate,avg_const]
  | succ j ih =>
    rw [Game.tape_mean,avg_pair,simulate,runTrial]
    apply avg_congr
    intro g
    apply avg_congr
    intro c
    simp only [sample,Fin.cons_zero,Fin.cons_succ,trialPay]
    split
    · exact avg_const _
    · exact ih

end Node
namespace Plan

variable (V : Plan p A) (P : Public p) (G : Generator p)

def learn (cap : ℕ) : (n : ℕ) → (Fin n → Batch p cap) → A → Option A
  | 0, _, a => some a
  | n+1, t, a =>
    let next := learn cap n (fun i => t i.succ)
    match V.step a with
    | .inl b => next b
    | .inr v => (v.sample P G cap (t 0)).bind next

def interact (x : Share p) : (n : ℕ) → (Fin n → Coins p) → A → A
  | 0, _, a => a
  | n+1, t, a =>
    let next := interact x n (fun i => t i.succ)
    match V.step a with
    | .inl b => next b
    | .inr v => next (v.realNext P G x (t 0))

theorem learn_law (cap : ℕ) (T : A → ℚ) (fail : ℚ) (n : ℕ) (a : A) :
    avg (fun t => payoff T fail (V.learn P G cap n t a)) =
      V.simulated P G T fail cap n a := by
  induction n generalizing a with
  | zero => simp [learn,payoff,simulated,avg_const]
  | succ n ih =>
    rw [Game.tape_mean,simulated]
    cases h : V.step a with
    | inl b => simp only [learn,h,Fin.cons_succ,ih,avg_const]
    | inr v =>
      simp only [h]
      rw [← Node.sample_law]
      apply avg_congr
      intro t
      simp only [learn,h,Fin.cons_succ,Fin.cons_zero]
      cases v.sample P G cap t with
      | none => exact avg_const _
      | some b => exact ih b

theorem interact_law (x : Share p) (T : A → ℚ) (n : ℕ) (a : A) :
    avg (fun t => T (V.interact P G x n t a)) = V.real P G x T n a := by
  induction n generalizing a with
  | zero => simp [interact,real,avg_const]
  | succ n ih =>
    rw [Game.tape_mean,real]
    cases h : V.step a with
    | inl b => simp only [interact,h,Fin.cons_succ,ih,avg_const]
    | inr v =>
      simp only [h]
      rw [Node.real]
      exact avg_congr fun t => by simp only [interact,h,Fin.cons_succ,Fin.cons_zero,ih]

end Plan
end Protocol
end SSEID
end
