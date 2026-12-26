import Paper.SlotTape

/-!
# Realizing a one-step test with finite advice and fresh coins
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Stretch
open Binding Game
open scoped Classical

variable {t r : ℕ} (g : Vec t → Vec (t+1)) {R : Type}

/-- Fill the block after the fixed prefix. At depth zero the
distinguishing experiment is the constant zero test. -/
def fill : (r : ℕ) → List (Vec 1) → Vec (t+1) → Option (Vec (t+r))
  | 0, _, _ => none
  | r+1, [], z => some (nextBlock g r z)
  | r+1, b :: bs, z => (fill r bs z).map (fun y => cons (t+r) (b,y))

theorem realizes {T : Vec (t+r) → ℚ} {U : Vec (t+1) → ℚ}
    (h : Focus g r T U) :
    ∃ bs : List (Vec 1), bs.length ≤ r ∧
      ∀ z, ((fill g r bs z).map T).getD 0 = U z := by
  induction h with
  | empty T => exact ⟨[],le_rfl,fun _ => rfl⟩
  | here r T => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | later r T U b _ ih =>
    obtain ⟨bs,hbs,hw⟩ := ih
    refine ⟨b::bs,Nat.succ_le_succ hbs,fun z => ?_⟩
    rw [← hw z,fill,Option.map_map]
    rfl

def inject (bs : List (Vec 1)) (f : Vec (t+r) → R → Bool)
    (z : Vec (t+1)) (u : R) := (fill g r bs z).any (fun y => f y u)

theorem realizes_bool [Fintype R] {T : Vec (t+r) → ℚ} {U : Vec (t+1) → ℚ}
    (h : Focus g r T U) (f : Vec (t+r) → R → Bool)
    (hf : ∀ y, avg (fun u => hit (f y u = true)) = T y) :
    ∃ bs : List (Vec 1), bs.length ≤ r ∧
      ∀ z, avg (fun u => hit (inject g bs f z u = true)) = U z := by
  obtain ⟨bs,hb,e⟩ := realizes g h
  refine ⟨bs,hb,fun z => ?_⟩
  rw [← e z]
  unfold inject
  cases fill g r bs z with
  | none => simp [hit,avg_value]
  | some y => exact hf y

end SSEID.Stretch

namespace SSEID.Protocol
open Game Binding Adversary
open scoped Classical
variable {p : Params} {s : ℕ} {R : Type}

namespace Learning
variable (E : Learning p) (G : Generator p)
abbrev Rand (R : Type) (a : E.Advice s) : Type :=
  match a with
  | none => Unit
  | some b => Plan.Draw p b R

instance randFin [Fintype R] (a : E.Advice s) : Fintype (E.Rand R a) := by
  cases a <;> simp only [Rand] <;> infer_instance

def sampleTest (F : Option E.A → R → Bool) (a : E.Advice s) :
    Pad p → E.Rand R a → Bool :=
  match a with
  | none => fun _ _ => false
  | some b => E.V.decidePad E.P G E.x b F

theorem test_law [Fintype R] (F : Option E.A → R → Bool)
    (h : respect F E.T E.fail) (a : E.Advice s) (u : Pad p) :
    avg (fun r => hit (E.sampleTest G F a u r = true)) = E.localTest G s a u := by
  cases a with
  | none => simp [sampleTest,localTest,hit,avg_value]
  | some b => exact E.V.decide_law E.P G E.x b F E.T E.fail h u

end Learning

namespace Attempt
variable (E : Attempt p) (G : Generator p)
abbrev Rand (a : E.Advice s) : Type :=
  match a with
  | none => Unit
  | some z => Plan.Draw p z.2 (FinalTape p p.rounds)

instance randFin (a : E.Advice s) : Fintype (E.Rand a) := by
  cases a <;> simp only [Rand] <;> infer_instance

def sampleTest (a : E.Advice s) : Pad p → E.Rand a → Bool :=
  match a with
  | none => fun _ _ => false
  | some z =>
      let P := publicKey p z.1
      (E.C.train P).decidePad P G (secret p z.1) z.2
        ((E.C.finalStage P).acceptTail P G p.rounds)

theorem test_law (a : E.Advice s) (u : Pad p) :
    avg (fun r => hit (E.sampleTest G a u r = true)) = E.localTest G s a u := by
  rcases a with _ | ⟨r,b⟩
  · simp [sampleTest,localTest,hit,avg_value]
  let P := publicKey p r
  exact (E.C.train P).decide_law P G (secret p r) b _ _ _
    ((E.C.finalStage P).respect_tail P G p.rounds) u

end Attempt
end SSEID.Protocol
end
