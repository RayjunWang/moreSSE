import Paper.PublicTape

/-!
# The tests at individual slots using independent finite tapes

A test has a fixed state, slot number, retry count, raw label and choice
of hybrid. It consumes a single pad, plus fresh independent coins.
A disabled slot returns false even when the test accepts on simulation failure.
-/

set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol
open Game Binding Codec
open scoped Classical
variable {p : Params} {A R : Type} {n cap : ℕ}

namespace Node
variable (v : Node p A) (P : Public p) (G : Generator p) (x : Share p)

def retry (g : Fin 4) (b : Bool) (m : ℕ) (u : Pad p) (t : Coins p × Batch p m) :=
  let f := localFrame p P G v.D (position g) x t.1
    (u + toe v.D (view p (missing p x t.1 b)))
  if g = v.label f.1 then some (v.retain f) else v.sample P G m t.2

theorem retry_law (T : A → ℚ) (fail : ℚ) (g : Fin 4) (b : Bool) (m : ℕ) (u : Pad p) :
    avg (fun t => payoff T fail (v.retry P G x g b m u t)) =
    v.padTest P G x T (v.simulate P G T fail m) g b u := by
  rw [avg_pair,padTest,hybridTest]
  apply avg_congr
  intro c
  simp only [retry,trialPay]
  split
  · exact avg_const _
  · exact v.sample_law P G T fail m

end Node

def respect [Fintype R] (F : Option A → R → Bool) (T : A → ℚ) (fail : ℚ) :=
  ∀ y, avg (fun t => hit (F y t = true)) = payoff T fail y

namespace Plan
variable (V : Plan p A) (P : Public p) (G : Generator p) (x : Share p)
variable (a : Slot A n cap)

abbrev Draw (p : Params) (a : Slot A n cap) (R : Type) :=
  (Coins p × Batch p a.2.2.1.val) × (Fin a.2.1.val → Batch p cap) × R

def decidePad (F : Option A → R → Bool) (u : Pad p) (t : Draw p a R) : Bool :=
  match V.step a.1 with
  | .inl _ => false
  | .inr v =>
    let y := v.retry P G x a.2.2.2.1 a.2.2.2.2 a.2.2.1.val u t.1
    F (y.bind (V.learn P G cap a.2.1.val t.2.1)) t.2.2

variable [Fintype R] (F : Option A → R → Bool) (T : A → ℚ) (fail : ℚ)

theorem suffix_law (h : respect F T fail) (y : Option A) (j : ℕ) :
    avg (fun t : (Fin j → Batch p cap) × R =>
      hit (F (y.bind (V.learn P G cap j t.1)) t.2 = true)) =
    payoff (V.simulated P G T fail cap j) fail y := by
  rw [avg_pair]
  simp only [h _]
  cases y with
  | none => exact avg_const _
  | some a => exact V.learn_law P G cap T fail j a

theorem decide_law (h : respect F T fail) (u : Pad p) :
    avg (fun t => hit (V.decidePad P G x a F u t = true)) =
    V.slotTest P G x T fail cap n a u := by
  simp only [decidePad,slotTest]
  cases V.step a.1 with
  | inl _ => simp [hit,avg_value]
  | inr v =>
    simp only
    rw [avg_pair,← Node.retry_law]
    apply avg_congr
    intro t
    exact V.suffix_law (cap := cap) P G F T fail h
      (v.retry P G x a.2.2.2.1 a.2.2.2.2 a.2.2.1.val u t) a.2.1.val

end Plan

namespace Prover
variable (C : Prover p A) (P : Public p) (G : Generator p) (j : ℕ)

def acceptTail (a : Option A) (t : FinalTape p j) : Bool :=
  a.any fun b => C.finalCheck P G j b t

theorem respect_tail : respect (C.acceptTail P G j) (C.session P G j) 0 := by
  intro a
  cases a with
  | none => simp [acceptTail,hit,payoff,avg_const]
  | some b => exact C.final_law P G j b

end Prover
end SSEID.Protocol
end
