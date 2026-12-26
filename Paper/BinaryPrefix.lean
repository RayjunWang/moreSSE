import Paper.CheckUnrestricted
import Paper.LagLength
import Paper.RegisterBounds

/-! # A self-delimiting encoding with a one-bit end marker -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
open ShortLag (digits)
namespace Binary
variable {m k l i j : ℕ} {A B : WilliamsSSE.Square}

def push (x t : ℕ) := 2^digits x * (1+2*(x+2^digits x*t))
def width (y : ℕ) := 2^y.factorization 2
def body (y : ℕ) := (y/width y)/2
def head (y : ℕ) := body y % width y
def tail (y : ℕ) := body y / width y

theorem fits (x : ℕ) : x < 2^digits x := Nat.lt_pow_succ_log_self (by decide) _

theorem width_push (x t : ℕ) : width (push x t) = 2^digits x := by
  have a (y : ℕ) : (1+2*y).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  rw [width,push,Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,a,add_zero]

theorem body_push (x t : ℕ) : body (push x t) = x+2^digits x*t := by
  rw [body,width_push,push,Nat.mul_div_cancel_left _ (by positivity)]
  omega

theorem head_push (x t : ℕ) : head (push x t) = x := by
  rw [head,width_push,body_push,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (fits _)]

theorem tail_push (x t : ℕ) : tail (push x t) = t := by
  rw [tail,width_push,body_push,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (fits _),zero_add]

theorem tail_le (y : ℕ) : tail y ≤ y :=
  (Nat.div_le_self ..).trans ((Nat.div_le_self ..).trans (Nat.div_le_self ..))

theorem push_bounds (x t : ℕ) :
    2^(digits x) * t ≤ push x t ∧ push x t < 2^(3*digits x) * (t+1) := by
  have r : 0 < 2^digits x := by positivity
  have z := fits x
  unfold push
  constructor
  · apply Nat.mul_le_mul_left
    have := Nat.le_mul_of_pos_left t r
    omega
  have e : 1+2*(x+2^digits x*t) < 2^digits x*2*(t+1) := by
    rw [Nat.mul_add _ t 1,Nat.mul_one,Nat.mul_right_comm _ 2 t]
    omega
  refine (Nat.mul_lt_mul_of_pos_left e r).trans_le ?_
  rw [← Nat.mul_assoc,← pow_succ,← pow_add]
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by decide) (by unfold digits;omega)

end Binary

end WilliamsSSE.Paper.Machine
end
