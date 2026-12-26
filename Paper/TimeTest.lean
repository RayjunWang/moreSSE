import Paper.TimeLoopView

/-! # Boolean tests on binary inputs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

variable {P Q : X → Prop}

open Classical in
def bit (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem bit_yes {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
@[simp] theorem bit_no {p : Prop} (h : ¬ p) : bit p = 0 := by simp [bit,h]
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit;split <;> omega

def Test (Γ : View X) (P : X → Prop) := Can Γ fun x => bit (P x)

theorem Can.zero (h : Can Γ f) : Test Γ (fun x => f x = 0) := by
  apply Can.branch h (S:=fun x => f x=0) fun _ => Iff.rfl
  · exact (Can.lit 1).congr fun y => (bit_yes y.property).symm
  · exact (Can.lit 0).congr fun y => (bit_no y.property).symm

theorem Can.le (h : Can Γ f) (g₁ : Can Γ g) : Test Γ (fun x => f x ≤ g x) := by
  simpa only [Nat.sub_eq_zero_iff_le] using (h.sub g₁).zero

theorem Can.lt (h : Can Γ f) (g₁ : Can Γ g) : Test Γ (fun x => f x < g x) :=
  (h.add (.lit 1)).le g₁

theorem Can.eq (h : Can Γ f) (g₁ : Can Γ g) : Test Γ (fun x => f x = g x) := by
  suffices (fun x => f x = g x) = (fun x => f x-g x+(g x-f x)=0) by
    rw [this];exact ((h.sub g₁).add (g₁.sub h)).zero
  funext x
  exact propext (by omega)

namespace Test
theorem can (h : Test Γ P) : Can Γ (fun x => bit (P x)) := h

theorem pull (h : Test Γ P) (u : Query Δ Γ) :
    Test Δ (fun y => P (u y)) := h.can.pull u

theorem congr (h : Test Γ P) (e : ∀ x, P x ↔ Q x) : Test Γ Q :=
  h.can.congr fun x => congrArg bit (propext (e x))

theorem const (p : Prop) : Test Γ (fun _ => p) := Can.lit (bit p)

theorem branch (p : Test Γ P) (h : Can (Γ.sub P) fun x => f x)
    (g : Can (Γ.sub (fun x => ¬ P x)) fun x => f x) : Can Γ f := by
  refine Can.branch ((Can.lit 1).sub p.can) (S:=P) (fun x => ?_) h g
  by_cases s : P x <;> simp [s]

theorem ite (p : Test Γ P) [DecidablePred P] (h : Can Γ a) (k : Can Γ b) :
    Can Γ (fun x => if P x then a x else b x) := by
  apply p.branch
  · exact (h.pull (Query.incl _ _)).congr fun y => (if_pos y.property).symm
  · exact (k.pull (Query.incl _ _)).congr fun y => (if_neg y.property).symm

theorem by_cases (p : Test Γ P) (h : Test (Γ.sub P) fun x => Q x)
    (g : Test (Γ.sub (fun x => ¬ P x)) fun x => Q x) : Test Γ Q :=
  p.branch h g

theorem not (p : Test Γ P) : Test Γ (fun x => ¬ P x) := by
  exact p.can.zero.congr fun x => by by_cases h : P x <;> simp [h]

theorem and (p : Test Γ P) (q : Test Γ Q) : Test Γ (fun x => P x ∧ Q x) := by
  apply p.by_cases
  · exact (q.pull (Query.incl _ _)).congr fun x => ⟨fun h => ⟨x.property,h⟩,And.right⟩
  · exact (Test.const False).congr fun x => ⟨False.elim,fun h => x.property h.1⟩

theorem or (p : Test Γ P) (q : Test Γ Q) : Test Γ (fun x => P x ∨ Q x) :=
  (p.not.and q.not).not.congr fun _ => by tauto

theorem imp (p : Test Γ P) (q : Test Γ Q) : Test Γ (fun x => P x → Q x) :=
  (p.not.or q).congr fun _ => by tauto

theorem iff (p : Test Γ P) (q : Test Γ Q) : Test Γ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => by tauto

theorem compute (p : Test Γ P) : Polytime Γ.size Γ.tag (fun x => bit (P x)) :=
  p.can.compute

end Test

end WilliamsSSE.Paper.Fast
end
