import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Factored recurrences and equally spaced observations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
abbrev Seq := ℕ → ℂ
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

def factor (a : ℂ) (y : Seq) (i : ℕ) := y (i+1) - a*y i

def apply : List ℂ → Seq → Seq
  | [], y => y
  | a::l, y => apply l (factor a y)

def Kills (l : List ℂ) (y : Seq) := ∀ i, apply l y i = 0

theorem append (l r : List ℂ) (y : Seq) : apply (l++r) y = apply r (apply l y) := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih => exact ih _

theorem commute (a b : ℂ) (y : Seq) :
    factor a (factor b y) = factor b (factor a y) := by
  funext i
  unfold factor
  ring

theorem front (a : ℂ) (l : List ℂ) (y : Seq) : apply l (factor a y) = factor a (apply l y) := by
  induction l generalizing y with
  | nil => rfl
  | cons b l ih => rw [apply,commute,ih,apply]

theorem perm (h : List.Perm l r) (y : Seq) : apply l y = apply r y := by
  induction h generalizing y with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap => rw [apply,apply,commute,apply,apply]
  | trans _ _ i j => exact (i _).trans (j _)

theorem Kills.first (p : Kills (a::l) y) (i m : ℕ) :
    apply l y (i+m) = a^m * apply l y i := by
  have g (j : ℕ) : apply l y (j+1) = a * apply l y j := by
    have e := p j
    rwa [apply,front,factor,sub_eq_zero] at e
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc,g,ih,pow_succ',mul_assoc]

def gap (a : ℂ) (m : ℕ) (y : Seq) (i : ℕ) := y i - (a^m)⁻¹ * y (i+m)

theorem gap_comm (a : ℂ) (m : ℕ) (l : List ℂ) (y : Seq) :
    apply l (gap a m y) = gap a m (apply l y) := by
  induction l generalizing y with
  | nil => rfl
  | cons b l ih =>
    have t : factor b (gap a m y) = gap a m (factor b y) := by
      funext i
      unfold factor gap
      rw [show i+1+m=i+m+1 by omega]
      ring
    rw [apply,t,ih,apply]

theorem Kills.residual (p : Kills (a::l) y) (v : a ≠ 0) (m : ℕ) :
    Kills l (gap a m y) := by
  intro i
  rw [gap_comm,gap,p.first,inv_mul_cancel_left₀ (pow_ne_zero _ v),sub_self]

end WilliamsSSE.Paper.Orbit
end
