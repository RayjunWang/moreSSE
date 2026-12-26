import Paper.TimeIndex
import Mathlib.Tactic.Ring

/-! # Signed values in polynomial time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

variable {r s t : X → ℤ} {S : X → Prop}
open Finset

structure Signed (Γ : View X) (f : X → ℤ) : Prop where
  pos : Can Γ (fun x => (f x).toNat)
  neg : Can Γ (fun x => (-f x).toNat)

theorem Signed.pull (p : Signed Γ r) (v : Query Δ Γ) :
    Signed Δ (fun y => r (v y)) := ⟨p.pos.pull v,p.neg.pull v⟩

theorem Signed.congr (p : Signed Γ r) (e : ∀ x, r x = s x) :
    Signed Γ s := funext e ▸ p

theorem Signed.natural (p : Can Γ f) : Signed Γ (fun x => (f x : ℤ)) :=
  ⟨p.congr fun _ => by simp,(Can.lit 0).congr fun _ => by omega⟩

theorem Signed.lit (z : ℤ) : Signed Γ (fun _ => z) := ⟨.lit _,.lit _⟩

theorem Signed.difference (p : Can Γ f) (q : Can Γ g)
    (h : ∀ x, (f x:ℤ)-g x = r x) : Signed Γ r :=
  ⟨(p.sub q).congr fun x => by have := h x;omega,(q.sub p).congr fun x => by have := h x;omega⟩

theorem Signed.abs (v : Signed Γ r) : Can Γ (fun x => (r x).natAbs) :=
  (v.pos.add v.neg).congr fun _ => by omega

theorem Signed.add (v : Signed Γ r) (w : Signed Γ s) :
    Signed Γ (fun x => r x+s x) :=
  difference (v.pos.add w.pos) (v.neg.add w.neg) fun _ => by omega

theorem Signed.minus (v : Signed Γ r) : Signed Γ (fun x => -r x) :=
  ⟨v.neg,v.pos.congr fun _ => by simp⟩

theorem Signed.sub (v : Signed Γ r) (w : Signed Γ s) :
    Signed Γ (fun x => r x-s x) :=
  (v.add w.minus).congr fun _ => (sub_eq_add_neg ..).symm

theorem split_int (z : ℤ) : (z.toNat:ℤ)-(-z).toNat=z := by omega

theorem Signed.mul (v : Signed Γ r) (w : Signed Γ s) :
    Signed Γ (fun x => r x*s x) := by
  refine difference ((v.pos.mul w.pos).add (v.neg.mul w.neg))
    ((v.pos.mul w.neg).add (v.neg.mul w.pos)) fun x => ?_
  apply Eq.trans _ (congrArg₂ (· * ·) (split_int (r x)) (split_int (s x)))
  simp only [Nat.cast_add,Nat.cast_mul]
  ring

theorem Signed.le (v : Signed Γ r) (w : Signed Γ s) :
    Test Γ (fun x => r x≤s x) :=
  ((v.pos.add w.neg).le (v.neg.add w.pos)).congr fun _ => by omega

theorem Signed.lt (v : Signed Γ r) (w : Signed Γ s) :
    Test Γ (fun x => r x<s x) := (w.le v).not.congr fun _ => not_le

theorem Signed.eq (v : Signed Γ r) (w : Signed Γ s) :
    Test Γ (fun x => r x=s x) :=
  ((v.le w).and (w.le v)).congr fun _ => le_antisymm_iff.symm

end WilliamsSSE.Paper.Fast
end
