import Paper.LagDisplayLift
import Mathlib.Tactic.Ring

/-! # Arithmetic for delays on the factors -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

def cost_orbit_feeBits_2 (N : ℕ) : ℕ :=
  Orbit.feeBits (cost_orbit_parameter_2 N) (N + N)

def est_orbit_feeBits_2 (N : ℕ) : ℕ :=
  6 * (valuePF N) * N + 6 * N

theorem bound_orbit_feeBits_2 (N : ℕ) :
    cost_orbit_feeBits_2 N ≤ est_orbit_feeBits_2 N := by
  calc
    _ ≤ (((((valuePF N) * 2) + (2 + (valuePF N))) + 1) * (N + N)) := by
      change (((((cost_orbit_parameter_2 N) * 2) + (2 + (cost_orbit_parameter_2 N))) + 1) * (N + N))
        ≤ _
      exact (Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (bound_orbit_parameter_2
        N) le_rfl) (Nat.add_le_add le_rfl (bound_orbit_parameter_2 N))) le_rfl) le_rfl)
    _ = _ := by
      unfold est_orbit_feeBits_2
      ring

def cost_orbit_intervalBits_2 (N : ℕ) : ℕ :=
  Orbit.intervalBits (cost_orbit_parameter_2 N) (N + N)

def est_orbit_intervalBits_2 (N : ℕ) : ℕ :=
  6 * (valuePF N) * N + 12 * N + 2

theorem bound_orbit_intervalBits_2 (N : ℕ) :
    cost_orbit_intervalBits_2 N ≤ est_orbit_intervalBits_2 N := by
  calc
    _ ≤ ((0 + ((((1 + (est_orbit_feeBits_2 N)) + (1 * (N + N))) + (N + N)) + (1 * (N + N)))) + 1) :=
      by
      change ((0 + ((((1 + (cost_orbit_feeBits_2 N)) + (1 * (N + N))) + (N + N)) + (1 * (N + N)))) +
        1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add le_rfl (bound_orbit_feeBits_2 N)) le_rfl) le_rfl) le_rfl)) le_rfl)
    _ = _ := by
      unfold est_orbit_feeBits_2 est_orbit_intervalBits_2
      ring

def cost_orbit_inverseBits_2 (N : ℕ) : ℕ :=
  Orbit.inverseBits (cost_orbit_parameter_2 N) (N + N)

def est_orbit_inverseBits_2 (N : ℕ) : ℕ :=
  2 * (valuePF N) * N + 2 * (valuePF N) + 2 * N + 1

theorem bound_orbit_inverseBits_2 (N : ℕ) :
    cost_orbit_inverseBits_2 N ≤ est_orbit_inverseBits_2 N := by
  calc
    _ ≤ ((valuePF N) + ((((N + N) + 0) + 1) + ((valuePF N) + ((valuePF N) * (N + N))))) := by
      change ((cost_orbit_parameter_2 N) + ((((N + N) + 0) + 1) + ((cost_orbit_parameter_2 N) +
        ((cost_orbit_parameter_2 N) * (N + N))))) ≤ _
      exact (Nat.add_le_add (bound_orbit_parameter_2 N) (Nat.add_le_add le_rfl (Nat.add_le_add
        (bound_orbit_parameter_2 N) (Nat.mul_le_mul (bound_orbit_parameter_2 N) le_rfl))))
    _ = _ := by
      unfold est_orbit_inverseBits_2
      ring

def cost_orbit_blockBits_2 (N : ℕ) : ℕ :=
  Orbit.blockBits (cost_orbit_parameter_2 N) (N + N)

def est_orbit_blockBits_2 (N : ℕ) : ℕ :=
  8 * (valuePF N) * N + 4 * (valuePF N) + 8 * N + 4

theorem bound_orbit_blockBits_2 (N : ℕ) :
    cost_orbit_blockBits_2 N ≤ est_orbit_blockBits_2 N := by
  calc
    _ ≤ ((est_orbit_inverseBits_2 N) + (1 + (((((valuePF N) + ((est_orbit_feeBits_2 N) + (valuePF
      N))) + 1) + 0) + 1))) := by
      change ((cost_orbit_inverseBits_2 N) + (1 + (((((cost_orbit_parameter_2 N) +
        ((cost_orbit_feeBits_2 N) + (cost_orbit_parameter_2 N))) + 1) + 0) + 1))) ≤ _
      exact (Nat.add_le_add (bound_orbit_inverseBits_2 N) (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound_orbit_parameter_2 N) (Nat.add_le_add
        (bound_orbit_feeBits_2 N) (bound_orbit_parameter_2 N))) le_rfl) le_rfl) le_rfl)))
    _ = _ := by
      unfold est_orbit_inverseBits_2 est_orbit_feeBits_2 est_orbit_blockBits_2
      ring

def cost_orbit_recoveryBits_2 (N : ℕ) : ℕ :=
  Orbit.recoveryBits (cost_orbit_parameter_2 N) (N + N)

def est_orbit_recoveryBits_2 (N : ℕ) : ℕ :=
  6 * (valuePF N) * N + 2 * (valuePF N) + 6 * N + 2

theorem bound_orbit_recoveryBits_2 (N : ℕ) :
    cost_orbit_recoveryBits_2 N ≤ est_orbit_recoveryBits_2 N := by
  calc
    _ ≤ ((2 + (valuePF N)) + ((est_orbit_feeBits_2 N) + (valuePF N))) := by
      change ((2 + (cost_orbit_parameter_2 N)) + ((cost_orbit_feeBits_2 N) + (cost_orbit_parameter_2
        N))) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (bound_orbit_parameter_2 N)) (Nat.add_le_add
        (bound_orbit_feeBits_2 N) (bound_orbit_parameter_2 N)))
    _ = _ := by
      unfold est_orbit_feeBits_2 est_orbit_recoveryBits_2
      ring

def cost_orbit_waitingBits_2 (N : ℕ) : ℕ :=
  Orbit.waitingBits (cost_orbit_parameter_2 N) (N + N)

def est_orbit_waitingBits_2 (N : ℕ) : ℕ :=
  20 * (valuePF N) * N + 6 * (valuePF N) + 32 * N + 13

theorem bound_orbit_waitingBits_2 (N : ℕ) :
    cost_orbit_waitingBits_2 N ≤ est_orbit_waitingBits_2 N := by
  calc
    _ ≤ ((((((((0 + ((N + N) + ((0 + (est_orbit_intervalBits_2 N)) + 1))) + 1) + (N + N)) + 1) +
      ((est_orbit_blockBits_2 N) + (N + N))) + 1) + (est_orbit_recoveryBits_2 N)) + 1) := by
      change ((((((((0 + ((N + N) + ((0 + (cost_orbit_intervalBits_2 N)) + 1))) + 1) + (N + N)) + 1)
        + ((cost_orbit_blockBits_2 N) + (N + N))) + 1) + (cost_orbit_recoveryBits_2 N)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
        (Nat.add_le_add (Nat.add_le_add le_rfl (bound_orbit_intervalBits_2 N)) le_rfl))) le_rfl)
        le_rfl) le_rfl) (Nat.add_le_add (bound_orbit_blockBits_2 N) le_rfl)) le_rfl)
        (bound_orbit_recoveryBits_2 N)) le_rfl)
    _ = _ := by
      unfold est_orbit_intervalBits_2 est_orbit_blockBits_2 est_orbit_recoveryBits_2
        est_orbit_waitingBits_2
      ring

def cost_orbit_exponentBits_2 (N : ℕ) : ℕ :=
  Orbit.exponentBits (N + N) (cost_orbit_width N) (cost_orbit_inputWidth_2 N)
    (cost_orbit_parameter_2 N) (cost_orbit_waitingBits_2 N)

def est_orbit_exponentBits_2 (N : ℕ) : ℕ :=
  8 * N ^ 3 + 20 * (valuePF N) * N + 24 * N ^ 2 + 7 * (valuePF N) + (valueq N) + (valuer N) + 42 * N
    + 18

theorem bound_orbit_exponentBits_2 (N : ℕ) :
    cost_orbit_exponentBits_2 N ≤ est_orbit_exponentBits_2 N := by
  calc
    _ ≤ ((((1 + (valuePF N)) + 1) + (((N + N) + (((((N + N) + (est_orbit_width N)) +
      (est_orbit_waitingBits_2 N)) + (est_orbit_inputWidth_2 N)) + 1)) + 1)) + 1) := by
      change ((((1 + (cost_orbit_parameter_2 N)) + 1) + (((N + N) + (((((N + N) + (cost_orbit_width
        N)) + (cost_orbit_waitingBits_2 N)) + (cost_orbit_inputWidth_2 N)) + 1)) + 1)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_orbit_parameter_2 N)) le_rfl) (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_orbit_width N))
        (bound_orbit_waitingBits_2 N)) (bound_orbit_inputWidth_2 N)) le_rfl)) le_rfl)) le_rfl)
    _ = _ := by
      unfold est_orbit_width est_orbit_waitingBits_2 est_orbit_inputWidth_2 est_orbit_exponentBits_2
      ring

def cost_orbit_timeBits_2 (N : ℕ) : ℕ :=
  Orbit.timeBits (N + N) (cost_orbit_powered_2 N) (2 * (N + N)) (cost_orbit_parameter_2 N)
    (cost_orbit_width N) (cost_orbit_inputWidth_2 N) (cost_orbit_parameter_2 N)

def est_orbit_timeBits_2 (N : ℕ) : ℕ :=
  48 * N ^ 4 + 128 * N ^ 3 + 40 * (valuePF N) * N + 72 * N ^ 2 + 13 * (valuePF N) + (valueq N) +
    (valuer N) + 84 * N + 38

theorem bound_orbit_timeBits_2 (N : ℕ) :
    cost_orbit_timeBits_2 N ≤ est_orbit_timeBits_2 N := by
  calc
    _ ≤ (((((N + N) + (est_orbit_waitingBits_2 N)) + 1) + ((2 * (N + N)) + (((N + N) +
      ((est_orbit_powered_2 N) * 2)) + (((((1 + (est_orbit_exponentBits_2 N)) + 2) + 1) + ((N + N) +
      (est_orbit_powered_2 N))) + 1)))) + 1) := by
      change (((((N + N) + (cost_orbit_waitingBits_2 N)) + 1) + ((2 * (N + N)) + (((N + N) +
        ((cost_orbit_powered_2 N) * 2)) + (((((1 + (cost_orbit_exponentBits_2 N)) + 2) + 1) + ((N +
        N) + (cost_orbit_powered_2 N))) + 1)))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_orbit_waitingBits_2 N)) le_rfl) (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add le_rfl (Nat.mul_le_mul (bound_orbit_powered_2 N) le_rfl)) (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_orbit_exponentBits_2 N)) le_rfl) le_rfl) (Nat.add_le_add le_rfl
        (bound_orbit_powered_2 N))) le_rfl)))) le_rfl)
    _ = _ := by
      unfold est_orbit_waitingBits_2 est_orbit_powered_2 est_orbit_exponentBits_2
        est_orbit_timeBits_2
      ring

def cost_orbit_stageBits_2 (N : ℕ) : ℕ :=
  Orbit.stageBits (N + N) (cost_shortLag_trimBits N) (((N + N) * (N + N)) + ((cost_corner_liftBits
    N) + (cost_stableOrder_readBits N)))

def est_orbit_stageBits_2 (N : ℕ) : ℕ :=
  48 * N ^ 4 + 128 * N ^ 3 + 40 * (valuePF N) * N + 72 * N ^ 2 + 13 * (valuePF N) + (valueq N) +
    (valuer N) + 84 * N + 38

theorem bound_orbit_stageBits_2 (N : ℕ) :
    cost_orbit_stageBits_2 N ≤ est_orbit_stageBits_2 N := by
  exact bound_orbit_timeBits_2 N

def cost_orbit_polynomial_2 (N : ℕ) : ℕ :=
  Orbit.polynomial (N + N) (cost_shortLag_trimBits N) (((N + N) * (N + N)) + ((cost_corner_liftBits
    N) + (cost_stableOrder_readBits N)))

theorem bound_orbit_polynomial_2 (N : ℕ) :
    cost_orbit_polynomial_2 N ≤ valueF N := by
  calc
    _ ≤ ((1 + ((0 + ((N + N) + (est_orbit_stageBits_2 N))) + 1)) * (N + N)) := by
      change ((1 + ((0 + ((N + N) + (cost_orbit_stageBits_2 N))) + 1)) * (N + N)) ≤ _
      exact (Nat.mul_le_mul (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add le_rfl
        (Nat.add_le_add le_rfl (bound_orbit_stageBits_2 N))) le_rfl)) le_rfl)
    _ = _ := by
      unfold est_orbit_stageBits_2 valueF valuePF valueA valueH
      ring

end WilliamsSSE.Paper.ShortLag.Numerics
