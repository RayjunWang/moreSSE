import Paper.TimeCount

/-! # Polynomial bounds on numbers of steps -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

def Tiny (n a : X → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ x, a x ≤ p.eval (n x)

namespace Tiny

theorem index : Tiny n n := ⟨Polynomial.X,fun _ => by simp⟩

theorem const (k : ℕ) : Tiny n (fun _ => k) := ⟨C k,fun _ => by simp⟩

theorem after (v : Tiny n a) (u : Y → X) : Tiny (fun y => n (u y)) (fun y => a (u y)) := by
  obtain ⟨p,t⟩ := v
  exact ⟨p,fun y => t (u y)⟩

theorem mono (v : Tiny n a) (h : ∀ x, b x ≤ a x) : Tiny n b := by
  obtain ⟨p,t⟩ := v
  exact ⟨p,fun x => (h x).trans (t x)⟩

theorem add (v : Tiny n a) (w : Tiny n b) : Tiny n (fun x => a x+b x) := by
  obtain ⟨p,t⟩ := v
  obtain ⟨q,r⟩ := w
  exact ⟨p+q,fun x => by rw [eval_add];exact Nat.add_le_add (t x) (r x)⟩

theorem mul (v : Tiny n a) (w : Tiny n b) : Tiny n (fun x => a x*b x) := by
  obtain ⟨p,t⟩ := v
  obtain ⟨q,r⟩ := w
  exact ⟨p*q,fun x => by rw [eval_mul];exact Nat.mul_le_mul (t x) (r x)⟩

theorem bound (v : Tiny n a) : Small n fun x => 2^a x := by
  obtain ⟨p,h⟩ := v
  exact ⟨p,fun x => Nat.pow_le_pow_right (by decide) (h x)⟩

theorem small (v : Tiny n a) : Small n a :=
  v.bound.mono fun _ => Nat.lt_two_pow_self.le

theorem power (q : Tiny n b) (s : Small n a) : Small n (fun x => a x^b x) := by
  obtain ⟨p,t⟩ := s
  obtain ⟨r,h⟩ := q
  refine ⟨p*r,fun x => ?_⟩
  rw [eval_mul,pow_mul]
  exact (Nat.pow_le_pow_left (t x) _).trans (Nat.pow_le_pow_right (by simp) (h x))

end Tiny

theorem widthBound (s : Small n a) : ∃ b : X → ℕ, Tiny n b ∧ ∀ x, a x<2^b x := by
  obtain ⟨p,t⟩ := s
  refine ⟨fun x => p.eval (n x)+1,⟨p+1,fun _ => by simp⟩,fun x => (t x).trans_lt ?_⟩
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end WilliamsSSE.Paper.Fast
end
