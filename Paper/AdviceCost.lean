import Paper.SlotCircuit

/-!
# Costs of the advice choices including zero sessions

When the family of trials is empty the maximizing test is the zero
function. We enlarge the slot bound by one solely to make its unused
tape well-typed. The extra slot never runs in the experiment.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Protocol Game Codec
open scoped Classical

namespace Advice
variable {p : Params} {A B : Type} {j c : ℕ}

def extend (a : Option (Plan.Slot A j c)) (d : A) (h : 0 < c) : Plan.Slot A (j+1) c :=
  match a with
  | none => (d,0,⟨0,h⟩,0,false)
  | some k => (k.1,k.2.1.castSucc,k.2.2)

def chosen (V : Plan p A) (P : Public p) (G : Generator p) (z : Share p)
    (T : A → ℚ) (fail : ℚ) (a : Option (Plan.Slot A j c)) : Pad p → ℚ :=
  match a with
  | none => fun _ => 0
  | some k => V.slotTest P G z T fail c j k

theorem law [Fintype B] (V : Plan p A) (P : Public p) (G : Generator p) (z : Share p)
    (T : A → ℚ) (fail : ℚ) (a : Option (Plan.Slot A j c)) (F : Option A → B → Bool)
    (hf : respect F T fail) (d : A) (h : 0 < c) (u : Pad p) :
    avg (fun t => hit ((a.isSome && V.decidePad P G z (extend a d h) F u t) = true)) =
      chosen V P G z T fail a u := by
  cases a with
  | none => simp [chosen,hit,avg_value]
  | some b =>
    simp only [Option.isSome_some,Bool.true_and]
    exact V.decide_law P G z b F T fail hf u

end Advice

variable {p : ℕ → Params} {G : ∀ n, Generator (p n)}
variable {A B : ℕ → Type} {Q : Ports A} {R : Ports B}
variable {j c : ℕ → ℕ}

theorem advised [∀ n, Fintype (B n)] [∀ n, Nonempty (A n)]
    (hp : Scale p) (hG : GenSize p G) (hj : Poly j) (hc : Poly c) (hc' : ∀ n, 0 < c n)
    (hq : Narrow Q) (hr : Fair R)
    {V : ∀ n, Plan (p n) (A n)}
    (hv : ∀ {X : ℕ → Type} {S : Ports X}, ReadsPlan S p Q (fun n _ => V n))
    (P : ∀ n, Public (p n)) (hfmt : ∀ n, format (p n) (P n))
    (z : ∀ n, Share (p n))
    {F : ∀ n, Option (A n) → B n → Bool}
    (hF : Cheap (Circuit.pair (opt Q) R) (fun n x => F n x.1 x.2))
    {T : ∀ n, A n → ℚ} {fail : ℕ → ℚ}
    (hf : ∀ n, respect (F n) (T n) (fail n)) (a : ∀ n, Option (Plan.Slot (A n) (j n) (c n))) :
    Testable (pad p) (fun n => Advice.chosen (V n) (P n) (G n) (z n) (T n) (fail n) (a n)) := by
  let d := fun n => Classical.choice (inferInstance : Nonempty (A n))
  let b := fun n => Advice.extend (a n) (d n) (hc' n)
  let H := fun n u t => (a n).isSome && (V n).decidePad (P n) (G n) (z n) (b n) (F n) u t
  have hb := hr.draws hp (hj.add (poly_const 1)) hc b
  apply Testable.tape hb H
  · have hi := Gets.input (Circuit.pair (pad p) (draws p b R))
    apply Cheap.gate (· && ·) (Cheap.const (fun n => (a n).isSome))
    exact hv.atSlot hp hG (Gets.fixed P) (fun n _ => hfmt n) hq (hj.add (poly_const 1)) hc b
      (F:=F) hF (Gets.fixed z) hi.fst hi.snd
  · exact fun n u =>
      Advice.law (V n) (P n) (G n) (z n) (T n) (fail n) (a n) (F n) (hf n) (d n) (hc' n) u

theorem rounds_pos (p : Params) : 0 < p.rounds := by
  unfold Params.rounds Params.tau
  omega

end SSEID.Circuit
end
