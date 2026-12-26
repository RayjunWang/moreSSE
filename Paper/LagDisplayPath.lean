import Paper.LagDisplayFrames
import Mathlib.Tactic.Ring

/-! # Arithmetic for the two delay estimates -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

def cost_forms_digitBits (N : ℕ) : ℕ :=
  Forms.digitBits (cost_corner_allowance N)

def est_forms_digitBits (N : ℕ) : ℕ :=
  (valueZ N) + 2

theorem bound_forms_digitBits (N : ℕ) :
    cost_forms_digitBits N ≤ est_forms_digitBits N := by
  calc
    _ ≤ (((1 + (valueZ N)) + 0) + 1) := by
      change (((1 + (cost_corner_allowance N)) + 0) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_corner_allowance N))
        le_rfl) le_rfl)
    _ = _ := by
      unfold est_forms_digitBits
      ring

def cost_forms_tupleBits (N : ℕ) : ℕ :=
  Forms.tupleBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_corner_allowance N)

theorem bound_forms_tupleBits (N : ℕ) :
    cost_forms_tupleBits N ≤ valuey N := by
  calc
    _ ≤ ((est_forms_digitBits N) * ((((N + N) * (N + N)) * ((N + N) * (N + N))) * (((N + N) * (N +
      N)) + 1))) := by
      change ((cost_forms_digitBits N) * ((((N + N) * (N + N)) * ((N + N) * (N + N))) * (((N + N) *
        (N + N)) + 1))) ≤ _
      exact (Nat.mul_le_mul (bound_forms_digitBits N) le_rfl)
    _ = _ := by
      unfold est_forms_digitBits valuey values
      ring

def cost_corner_pathBits (N : ℕ) : ℕ :=
  Corner.pathBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_corner_allowance N) (N +
    (cost_comparisons_stateBits N))

theorem bound_corner_pathBits (N : ℕ) :
    cost_corner_pathBits N ≤ valuet N := by
  calc
    _ ≤ (((valuey N) + ((N + (valueK N)) + (((1 + (valuey N)) + 0) + 1))) + 1) := by
      change (((cost_forms_tupleBits N) + ((N + (cost_comparisons_stateBits N)) + (((1 +
        (cost_forms_tupleBits N)) + 0) + 1))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (bound_forms_tupleBits N) (Nat.add_le_add
        (Nat.add_le_add le_rfl (bound_comparisons_stateBits N)) (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add le_rfl (bound_forms_tupleBits N)) le_rfl) le_rfl))) le_rfl)
    _ = _ := by
      unfold valuet
      ring

def cost_corner_mulBits_6 (N : ℕ) : ℕ :=
  Corner.mulBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N) (cost_stableOrder_idBits N)
    ((cost_stableOrder_coverBits N) + (((0 + (((((N + N) * (N + N)) + ((N + N) * (N + N))) +
    (cost_stableOrder_coverBits N)) + (cost_stableOrder_tableBits N))) + 1) * (((N + N) * (N + N)) +
    1)))

def est_corner_mulBits_6 (N : ℕ) : ℕ :=
  32 * N ^ 4 + 4 * (valuea N) * N ^ 2 + 4 * (valuem N) * N ^ 2 + 20 * N ^ 2 + 2 * (valuea N) +
    (valueb N) + 2 * (valuem N) + 1

theorem bound_corner_mulBits_6 (N : ℕ) :
    cost_corner_mulBits_6 N ≤ est_corner_mulBits_6 N := by
  calc
    _ ≤ (((N + N) * (N + N)) + (((valuem N) + (((0 + (((((N + N) * (N + N)) + ((N + N) * (N + N))) +
      (valuem N)) + (valuea N))) + 1) * (((N + N) * (N + N)) + 1))) + (((N + N) * (N + N)) +
      ((valueb N) + (valuea N))))) := by
      change (((N + N) * (N + N)) + (((cost_stableOrder_coverBits N) + (((0 + (((((N + N) * (N + N))
        + ((N + N) * (N + N))) + (cost_stableOrder_coverBits N)) + (cost_stableOrder_tableBits N)))
        + 1) * (((N + N) * (N + N)) + 1))) + (((N + N) * (N + N)) + ((cost_stableOrder_idBits N) +
        (cost_stableOrder_tableBits N))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add (bound_stableOrder_coverBits N)
        (Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add
        le_rfl (bound_stableOrder_coverBits N)) (bound_stableOrder_tableBits N))) le_rfl) le_rfl))
        (Nat.add_le_add le_rfl (Nat.add_le_add (bound_stableOrder_idBits N)
        (bound_stableOrder_tableBits N)))))
    _ = _ := by
      unfold est_corner_mulBits_6
      ring

def cost_corner_mulBits_7 (N : ℕ) : ℕ :=
  Corner.mulBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N) (cost_corner_mulBits_6 N)
    (cost_stableOrder_idBits N)

def est_corner_mulBits_7 (N : ℕ) : ℕ :=
  32 * N ^ 4 + 4 * (valuea N) * N ^ 2 + 4 * (valuem N) * N ^ 2 + 28 * N ^ 2 + 3 * (valuea N) + 2 *
    (valueb N) + 2 * (valuem N) + 1

theorem bound_corner_mulBits_7 (N : ℕ) :
    cost_corner_mulBits_7 N ≤ est_corner_mulBits_7 N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((valueb N) + (((N + N) * (N + N)) + ((est_corner_mulBits_6 N) +
      (valuea N))))) := by
      change (((N + N) * (N + N)) + ((cost_stableOrder_idBits N) + (((N + N) * (N + N)) +
        ((cost_corner_mulBits_6 N) + (cost_stableOrder_tableBits N))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_stableOrder_idBits N) (Nat.add_le_add
        le_rfl (Nat.add_le_add (bound_corner_mulBits_6 N) (bound_stableOrder_tableBits N)))))
    _ = _ := by
      unfold est_corner_mulBits_6 est_corner_mulBits_7
      ring

def cost_corner_capBits (N : ℕ) : ℕ :=
  Corner.capBits ((N + N) * (N + N)) (((N + N) * (N + N)) + 1) (cost_stableOrder_tableBits N)
    (cost_stableOrder_idBits N) (cost_stableOrder_coverBits N)

def est_corner_capBits (N : ℕ) : ℕ :=
  32 * N ^ 4 + 4 * (valuea N) * N ^ 2 + 4 * (valuem N) * N ^ 2 + 32 * N ^ 2 + 3 * (valuea N) + 2 *
    (valueb N) + 2 * (valuem N) + 1

theorem bound_corner_capBits (N : ℕ) :
    cost_corner_capBits N ≤ est_corner_capBits N := by
  calc
    _ ≤ (((N + N) * (N + N)) + (est_corner_mulBits_7 N)) := by
      change (((N + N) * (N + N)) + (cost_corner_mulBits_7 N)) ≤ _
      exact (Nat.add_le_add le_rfl (bound_corner_mulBits_7 N))
    _ = _ := by
      unfold est_corner_mulBits_7 est_corner_capBits
      ring

def cost_corner_precisionBits (N : ℕ) : ℕ :=
  Corner.precisionBits ((N + N) * (N + N)) (((N + N) * (N + N)) + 1) (cost_stableOrder_tableBits N)
    (cost_stableOrder_idBits N) (cost_stableOrder_coverBits N) (N + (cost_comparisons_stateBits N))

theorem bound_corner_precisionBits (N : ℕ) :
    cost_corner_precisionBits N ≤ valuez N := by
  calc
    _ ≤ (((((N + N) * (N + N)) + 1) + (((N + N) * (N + N)) + ((N + (valueK N)) + (est_corner_capBits
      N)))) + (((0 + (((((N + N) * (N + N)) + ((N + N) * (N + N))) + ((((N + N) * (N + N)) + 1) +
      (((N + N) * (N + N)) + ((N + (valueK N)) + (est_corner_capBits N))))) + (valuea N))) + 1) *
      (((N + N) * (N + N)) + 1))) := by
      change (((((N + N) * (N + N)) + 1) + (((N + N) * (N + N)) + ((N + (cost_comparisons_stateBits
        N)) + (cost_corner_capBits N)))) + (((0 + (((((N + N) * (N + N)) + ((N + N) * (N + N))) +
        ((((N + N) * (N + N)) + 1) + (((N + N) * (N + N)) + ((N + (cost_comparisons_stateBits N)) +
        (cost_corner_capBits N))))) + (cost_stableOrder_tableBits N))) + 1) * (((N + N) * (N + N)) +
        1))) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add le_rfl (bound_comparisons_stateBits N)) (bound_corner_capBits N))))
        (Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add
        le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_comparisons_stateBits N)) (bound_corner_capBits N))))) (bound_stableOrder_tableBits
        N))) le_rfl) le_rfl))
    _ = _ := by
      unfold est_corner_capBits valuez values
      ring

def cost_orbit_powered (N : ℕ) : ℕ :=
  Orbit.powered (N + N) (cost_shortLag_trimBits N) (N + N)

def est_orbit_powered (N : ℕ) : ℕ :=
  4 * N ^ 3 + 10 * N ^ 2 + 2 * N

theorem bound_orbit_powered (N : ℕ) :
    cost_orbit_powered N ≤ est_orbit_powered N := by
  calc
    _ ≤ (((N + N) + (est_shortLag_trimBits N)) * (N + N)) := by
      change (((N + N) + (cost_shortLag_trimBits N)) * (N + N)) ≤ _
      exact (Nat.mul_le_mul (Nat.add_le_add le_rfl (bound_shortLag_trimBits N)) le_rfl)
    _ = _ := by
      unfold est_shortLag_trimBits est_orbit_powered
      ring

def cost_orbit_width (N : ℕ) : ℕ :=
  Orbit.width (N + N) (cost_shortLag_trimBits N)

def est_orbit_width (N : ℕ) : ℕ :=
  4 * N ^ 3 + 10 * N ^ 2 + 2 * N

theorem bound_orbit_width (N : ℕ) :
    cost_orbit_width N ≤ est_orbit_width N := by
  exact bound_orbit_powered N

def cost_orbit_powered_2 (N : ℕ) : ℕ :=
  Orbit.powered (N + N) (cost_orbit_width N) (2 * (N + N))

def est_orbit_powered_2 (N : ℕ) : ℕ :=
  16 * N ^ 4 + 40 * N ^ 3 + 16 * N ^ 2

theorem bound_orbit_powered_2 (N : ℕ) :
    cost_orbit_powered_2 N ≤ est_orbit_powered_2 N := by
  calc
    _ ≤ (((N + N) + (est_orbit_width N)) * (2 * (N + N))) := by
      change (((N + N) + (cost_orbit_width N)) * (2 * (N + N))) ≤ _
      exact (Nat.mul_le_mul (Nat.add_le_add le_rfl (bound_orbit_width N)) le_rfl)
    _ = _ := by
      unfold est_orbit_width est_orbit_powered_2
      ring

def cost_orbit_rangeCost (N : ℕ) : ℕ :=
  Orbit.rangeCost (N + N) (cost_shortLag_trimBits N) (((N + N) * (N + N)) +
    ((((cost_stableOrder_idBits N) + (cost_corner_precisionBits N)) + 1) +
    (cost_stableOrder_readBits N))) (N + N)

def est_orbit_rangeCost (N : ℕ) : ℕ :=
  4 * N ^ 3 + 14 * N ^ 2 + (valueb N) + (valuer N) + 4 * N + (valuez N) + 1

theorem bound_orbit_rangeCost (N : ℕ) :
    cost_orbit_rangeCost N ≤ est_orbit_rangeCost N := by
  calc
    _ ≤ ((N + N) + ((est_orbit_powered N) + (((N + N) * (N + N)) + ((((valueb N) + (valuez N)) + 1)
      + (valuer N))))) := by
      change ((N + N) + ((cost_orbit_powered N) + (((N + N) * (N + N)) + ((((cost_stableOrder_idBits
        N) + (cost_corner_precisionBits N)) + 1) + (cost_stableOrder_readBits N))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_orbit_powered N) (Nat.add_le_add le_rfl
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound_stableOrder_idBits N)
        (bound_corner_precisionBits N)) le_rfl) (bound_stableOrder_readBits N)))))
    _ = _ := by
      unfold est_orbit_powered est_orbit_rangeCost
      ring

def cost_orbit_inputWidth (N : ℕ) : ℕ :=
  Orbit.inputWidth (N + N) (cost_shortLag_trimBits N) (((N + N) * (N + N)) +
    ((((cost_stableOrder_idBits N) + (cost_corner_precisionBits N)) + 1) +
    (cost_stableOrder_readBits N)))

def est_orbit_inputWidth (N : ℕ) : ℕ :=
  4 * N ^ 3 + 14 * N ^ 2 + (valueb N) + (valuer N) + 4 * N + (valuez N) + 1

theorem bound_orbit_inputWidth (N : ℕ) :
    cost_orbit_inputWidth N ≤ est_orbit_inputWidth N := by
  exact bound_orbit_rangeCost N

def cost_orbit_detBits (N : ℕ) : ℕ :=
  Orbit.detBits (N + N) (N + N) (((((cost_orbit_width N) + (cost_orbit_width N)) + 1) + 0) + 1)

def est_orbit_detBits (N : ℕ) : ℕ :=
  16 * N ^ 4 + 40 * N ^ 3 + 16 * N ^ 2 + 4 * N

theorem bound_orbit_detBits (N : ℕ) :
    cost_orbit_detBits N ≤ est_orbit_detBits N := by
  calc
    _ ≤ (((N + N) * (N + N)) + (((N + N) + (((((est_orbit_width N) + (est_orbit_width N)) + 1) + 0)
      + 1)) * (N + N))) := by
      change (((N + N) * (N + N)) + (((N + N) + (((((cost_orbit_width N) + (cost_orbit_width N)) +
        1) + 0) + 1)) * (N + N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound_orbit_width N) (bound_orbit_width N))
        le_rfl) le_rfl) le_rfl)) le_rfl))
    _ = _ := by
      unfold est_orbit_width est_orbit_detBits
      ring

end WilliamsSSE.Paper.ShortLag.Numerics
