import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.GCongr

/-! # Small registers in the space argument

The size parameter need not be the value of a register. In particular
it can refer to the size of an initial pair of matrices throughout
all changes of context. -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}

def Small (n f : X → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, f x ≤ 2^p.eval (n x)

namespace Small

theorem mono (h : Small n g) (u : ∀ x, f x ≤ g x) : Small n f := by
  obtain ⟨p,v⟩ := h
  exact ⟨p,fun x => (u x).trans (v x)⟩

theorem const (c : ℕ) : Small n (fun _ => c) :=
  ⟨C c,fun _ => by rw [eval_C];exact (Nat.lt_two_pow_self).le⟩

theorem identity : Small n n :=
  ⟨Polynomial.X,fun _ => by rw [eval_X];exact (Nat.lt_two_pow_self).le⟩

theorem after (u : Y → X) (h : Small n f) :
    Small (fun y => n (u y)) (fun y => f (u y)) := by
  obtain ⟨p,v⟩ := h
  exact ⟨p,fun y => v (u y)⟩

theorem mul (s : Small n f) (t : Small n g) :
    Small n (fun x => f x*g x) := by
  obtain ⟨p,u⟩ := s
  obtain ⟨q,v⟩ := t
  exact ⟨p+q,fun x => by rw [eval_add,pow_add];exact Nat.mul_le_mul (u x) (v x)⟩

theorem add (s : Small n f) (t : Small n g) :
    Small n (fun x => f x+g x) := by
  obtain ⟨p,u⟩ := s
  obtain ⟨q,v⟩ := t
  refine ⟨p+q+1,fun x => ?_⟩
  rw [eval_add,eval_add,eval_one,pow_succ,mul_two]
  exact Nat.add_le_add ((u x).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    ((v x).trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem pair (s : Small n f) (t : Small n g) :
    Small n (fun x => Nat.pair (f x) (g x)) := by
  have u := (s.add t).add (const 1)
  apply (u.mul u).mono
  intro x
  apply (Nat.pair_lt_max_add_one_sq _ _).le.trans
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

end Small

abbrev Cells := ℕ → ℕ → Prop
abbrev Env := List Cells

structure View (X : Type) where
  size : X → ℕ
  tag : X → ℕ
  bound : Small size tag
  env : X → Env

end WilliamsSSE.Paper.Machine
end
