import Paper.LagDisplayOrbit
import Mathlib.Tactic.Ring

/-! # Arithmetic for the first orbit calculation -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

def cost_orbit_feeBits (N : ℕ) : ℕ :=
  Orbit.feeBits (cost_orbit_parameter N) (N + N)

def est_orbit_feeBits (N : ℕ) : ℕ :=
  6 * (valuePS N) * N + 6 * N

theorem bound_orbit_feeBits (N : ℕ) :
    cost_orbit_feeBits N ≤ est_orbit_feeBits N := by
  calc
    _ ≤ (((((valuePS N) * 2) + (2 + (valuePS N))) + 1) * (N + N)) := by
      change (((((cost_orbit_parameter N) * 2) + (2 + (cost_orbit_parameter N))) + 1) * (N + N)) ≤ _
      exact (Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (bound_orbit_parameter
        N) le_rfl) (Nat.add_le_add le_rfl (bound_orbit_parameter N))) le_rfl) le_rfl)
    _ = _ := by
      unfold est_orbit_feeBits
      ring

def cost_orbit_intervalBits (N : ℕ) : ℕ :=
  Orbit.intervalBits (cost_orbit_parameter N) (N + N)

def est_orbit_intervalBits (N : ℕ) : ℕ :=
  6 * (valuePS N) * N + 12 * N + 2

theorem bound_orbit_intervalBits (N : ℕ) :
    cost_orbit_intervalBits N ≤ est_orbit_intervalBits N := by
  calc
    _ ≤ ((0 + ((((1 + (est_orbit_feeBits N)) + (1 * (N + N))) + (N + N)) + (1 * (N + N)))) + 1) :=
      by
      change ((0 + ((((1 + (cost_orbit_feeBits N)) + (1 * (N + N))) + (N + N)) + (1 * (N + N)))) +
        1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add le_rfl (bound_orbit_feeBits N)) le_rfl) le_rfl) le_rfl)) le_rfl)
    _ = _ := by
      unfold est_orbit_feeBits est_orbit_intervalBits
      ring

def cost_orbit_inverseBits (N : ℕ) : ℕ :=
  Orbit.inverseBits (cost_orbit_parameter N) (N + N)

def est_orbit_inverseBits (N : ℕ) : ℕ :=
  2 * (valuePS N) * N + 2 * (valuePS N) + 2 * N + 1

theorem bound_orbit_inverseBits (N : ℕ) :
    cost_orbit_inverseBits N ≤ est_orbit_inverseBits N := by
  calc
    _ ≤ ((valuePS N) + ((((N + N) + 0) + 1) + ((valuePS N) + ((valuePS N) * (N + N))))) := by
      change ((cost_orbit_parameter N) + ((((N + N) + 0) + 1) + ((cost_orbit_parameter N) +
        ((cost_orbit_parameter N) * (N + N))))) ≤ _
      exact (Nat.add_le_add (bound_orbit_parameter N) (Nat.add_le_add le_rfl (Nat.add_le_add
        (bound_orbit_parameter N) (Nat.mul_le_mul (bound_orbit_parameter N) le_rfl))))
    _ = _ := by
      unfold est_orbit_inverseBits
      ring

def cost_orbit_blockBits (N : ℕ) : ℕ :=
  Orbit.blockBits (cost_orbit_parameter N) (N + N)

def est_orbit_blockBits (N : ℕ) : ℕ :=
  8 * (valuePS N) * N + 4 * (valuePS N) + 8 * N + 4

theorem bound_orbit_blockBits (N : ℕ) :
    cost_orbit_blockBits N ≤ est_orbit_blockBits N := by
  calc
    _ ≤ ((est_orbit_inverseBits N) + (1 + (((((valuePS N) + ((est_orbit_feeBits N) + (valuePS N))) +
      1) + 0) + 1))) := by
      change ((cost_orbit_inverseBits N) + (1 + (((((cost_orbit_parameter N) + ((cost_orbit_feeBits
        N) + (cost_orbit_parameter N))) + 1) + 0) + 1))) ≤ _
      exact (Nat.add_le_add (bound_orbit_inverseBits N) (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound_orbit_parameter N) (Nat.add_le_add
        (bound_orbit_feeBits N) (bound_orbit_parameter N))) le_rfl) le_rfl) le_rfl)))
    _ = _ := by
      unfold est_orbit_inverseBits est_orbit_feeBits est_orbit_blockBits
      ring

def cost_orbit_recoveryBits (N : ℕ) : ℕ :=
  Orbit.recoveryBits (cost_orbit_parameter N) (N + N)

def est_orbit_recoveryBits (N : ℕ) : ℕ :=
  6 * (valuePS N) * N + 2 * (valuePS N) + 6 * N + 2

theorem bound_orbit_recoveryBits (N : ℕ) :
    cost_orbit_recoveryBits N ≤ est_orbit_recoveryBits N := by
  calc
    _ ≤ ((2 + (valuePS N)) + ((est_orbit_feeBits N) + (valuePS N))) := by
      change ((2 + (cost_orbit_parameter N)) + ((cost_orbit_feeBits N) + (cost_orbit_parameter N)))
        ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (bound_orbit_parameter N)) (Nat.add_le_add
        (bound_orbit_feeBits N) (bound_orbit_parameter N)))
    _ = _ := by
      unfold est_orbit_feeBits est_orbit_recoveryBits
      ring

def cost_orbit_waitingBits (N : ℕ) : ℕ :=
  Orbit.waitingBits (cost_orbit_parameter N) (N + N)

def est_orbit_waitingBits (N : ℕ) : ℕ :=
  20 * (valuePS N) * N + 6 * (valuePS N) + 32 * N + 13

theorem bound_orbit_waitingBits (N : ℕ) :
    cost_orbit_waitingBits N ≤ est_orbit_waitingBits N := by
  calc
    _ ≤ ((((((((0 + ((N + N) + ((0 + (est_orbit_intervalBits N)) + 1))) + 1) + (N + N)) + 1) +
      ((est_orbit_blockBits N) + (N + N))) + 1) + (est_orbit_recoveryBits N)) + 1) := by
      change ((((((((0 + ((N + N) + ((0 + (cost_orbit_intervalBits N)) + 1))) + 1) + (N + N)) + 1) +
        ((cost_orbit_blockBits N) + (N + N))) + 1) + (cost_orbit_recoveryBits N)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
        (Nat.add_le_add (Nat.add_le_add le_rfl (bound_orbit_intervalBits N)) le_rfl))) le_rfl)
        le_rfl) le_rfl) (Nat.add_le_add (bound_orbit_blockBits N) le_rfl)) le_rfl)
        (bound_orbit_recoveryBits N)) le_rfl)
    _ = _ := by
      unfold est_orbit_intervalBits est_orbit_blockBits est_orbit_recoveryBits est_orbit_waitingBits
      ring

def cost_orbit_exponentBits (N : ℕ) : ℕ :=
  Orbit.exponentBits (N + N) (cost_orbit_width N) (cost_orbit_inputWidth N) (cost_orbit_parameter N)
    (cost_orbit_waitingBits N)

def est_orbit_exponentBits (N : ℕ) : ℕ :=
  8 * N ^ 3 + 20 * (valuePS N) * N + 24 * N ^ 2 + 7 * (valuePS N) + (valueb N) + (valuer N) + 42 * N
    + (valuez N) + 19

theorem bound_orbit_exponentBits (N : ℕ) :
    cost_orbit_exponentBits N ≤ est_orbit_exponentBits N := by
  calc
    _ ≤ ((((1 + (valuePS N)) + 1) + (((N + N) + (((((N + N) + (est_orbit_width N)) +
      (est_orbit_waitingBits N)) + (est_orbit_inputWidth N)) + 1)) + 1)) + 1) := by
      change ((((1 + (cost_orbit_parameter N)) + 1) + (((N + N) + (((((N + N) + (cost_orbit_width
        N)) + (cost_orbit_waitingBits N)) + (cost_orbit_inputWidth N)) + 1)) + 1)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_orbit_parameter N)) le_rfl) (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_orbit_width N))
        (bound_orbit_waitingBits N)) (bound_orbit_inputWidth N)) le_rfl)) le_rfl)) le_rfl)
    _ = _ := by
      unfold est_orbit_width est_orbit_waitingBits est_orbit_inputWidth est_orbit_exponentBits
      ring

def cost_orbit_timeBits (N : ℕ) : ℕ :=
  Orbit.timeBits (N + N) (cost_orbit_powered_2 N) (2 * (N + N)) (cost_orbit_parameter N)
    (cost_orbit_width N) (cost_orbit_inputWidth N) (cost_orbit_parameter N)

def est_orbit_timeBits (N : ℕ) : ℕ :=
  48 * N ^ 4 + 128 * N ^ 3 + 40 * (valuePS N) * N + 72 * N ^ 2 + 13 * (valuePS N) + (valueb N) +
    (valuer N) + 84 * N + (valuez N) + 39

theorem bound_orbit_timeBits (N : ℕ) :
    cost_orbit_timeBits N ≤ est_orbit_timeBits N := by
  calc
    _ ≤ (((((N + N) + (est_orbit_waitingBits N)) + 1) + ((2 * (N + N)) + (((N + N) +
      ((est_orbit_powered_2 N) * 2)) + (((((1 + (est_orbit_exponentBits N)) + 2) + 1) + ((N + N) +
      (est_orbit_powered_2 N))) + 1)))) + 1) := by
      change (((((N + N) + (cost_orbit_waitingBits N)) + 1) + ((2 * (N + N)) + (((N + N) +
        ((cost_orbit_powered_2 N) * 2)) + (((((1 + (cost_orbit_exponentBits N)) + 2) + 1) + ((N + N)
        + (cost_orbit_powered_2 N))) + 1)))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_orbit_waitingBits N)) le_rfl) (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add
        le_rfl (Nat.mul_le_mul (bound_orbit_powered_2 N) le_rfl)) (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_orbit_exponentBits N)) le_rfl)
        le_rfl) (Nat.add_le_add le_rfl (bound_orbit_powered_2 N))) le_rfl)))) le_rfl)
    _ = _ := by
      unfold est_orbit_waitingBits est_orbit_powered_2 est_orbit_exponentBits est_orbit_timeBits
      ring

def cost_orbit_stageBits (N : ℕ) : ℕ :=
  Orbit.stageBits (N + N) (cost_shortLag_trimBits N) (((N + N) * (N + N)) +
    ((((cost_stableOrder_idBits N) + (cost_corner_precisionBits N)) + 1) +
    (cost_stableOrder_readBits N)))

def est_orbit_stageBits (N : ℕ) : ℕ :=
  48 * N ^ 4 + 128 * N ^ 3 + 40 * (valuePS N) * N + 72 * N ^ 2 + 13 * (valuePS N) + (valueb N) +
    (valuer N) + 84 * N + (valuez N) + 39

theorem bound_orbit_stageBits (N : ℕ) :
    cost_orbit_stageBits N ≤ est_orbit_stageBits N := by
  exact bound_orbit_timeBits N

def cost_orbit_polynomial (N : ℕ) : ℕ :=
  Orbit.polynomial (N + N) (cost_shortLag_trimBits N) (((N + N) * (N + N)) +
    ((((cost_stableOrder_idBits N) + (cost_corner_precisionBits N)) + 1) +
    (cost_stableOrder_readBits N)))

theorem bound_orbit_polynomial (N : ℕ) :
    cost_orbit_polynomial N ≤ valueS N := by
  calc
    _ ≤ ((1 + ((0 + ((N + N) + (est_orbit_stageBits N))) + 1)) * (N + N)) := by
      change ((1 + ((0 + ((N + N) + (cost_orbit_stageBits N))) + 1)) * (N + N)) ≤ _
      exact (Nat.mul_le_mul (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add le_rfl
        (Nat.add_le_add le_rfl (bound_orbit_stageBits N))) le_rfl)) le_rfl)
    _ = _ := by
      unfold est_orbit_stageBits valueS valuePS valueA valueH
      ring

end WilliamsSSE.Paper.ShortLag.Numerics
