import Paper.LagDisplayDelay
import Mathlib.Tactic.Ring

/-! # Arithmetic for the second set of parameters -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

def cost_orbit_rangeCost_2 (N : ℕ) : ℕ :=
  Orbit.rangeCost (N + N) (cost_shortLag_trimBits N) (((N + N) * (N + N)) + ((cost_corner_liftBits
    N) + (cost_stableOrder_readBits N))) (N + N)

def est_orbit_rangeCost_2 (N : ℕ) : ℕ :=
  4 * N ^ 3 + 14 * N ^ 2 + (valueq N) + (valuer N) + 4 * N

theorem bound_orbit_rangeCost_2 (N : ℕ) :
    cost_orbit_rangeCost_2 N ≤ est_orbit_rangeCost_2 N := by
  calc
    _ ≤ ((N + N) + ((est_orbit_powered N) + (((N + N) * (N + N)) + ((valueq N) + (valuer N))))) :=
      by
      change ((N + N) + ((cost_orbit_powered N) + (((N + N) * (N + N)) + ((cost_corner_liftBits N) +
        (cost_stableOrder_readBits N))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_orbit_powered N) (Nat.add_le_add le_rfl
        (Nat.add_le_add (bound_corner_liftBits N) (bound_stableOrder_readBits N)))))
    _ = _ := by
      unfold est_orbit_powered est_orbit_rangeCost_2
      ring

def cost_orbit_inputWidth_2 (N : ℕ) : ℕ :=
  Orbit.inputWidth (N + N) (cost_shortLag_trimBits N) (((N + N) * (N + N)) + ((cost_corner_liftBits
    N) + (cost_stableOrder_readBits N)))

def est_orbit_inputWidth_2 (N : ℕ) : ℕ :=
  4 * N ^ 3 + 14 * N ^ 2 + (valueq N) + (valuer N) + 4 * N

theorem bound_orbit_inputWidth_2 (N : ℕ) :
    cost_orbit_inputWidth_2 N ≤ est_orbit_inputWidth_2 N := by
  exact bound_orbit_rangeCost_2 N

def cost_orbit_dataBits_2 (N : ℕ) : ℕ :=
  Orbit.dataBits (N + N) (N + N) (cost_orbit_width N) (cost_orbit_inputWidth_2 N) ((N + N) +
    (cost_orbit_detBits N))

def est_orbit_dataBits_2 (N : ℕ) : ℕ :=
  80 * N ^ 4 + 204 * N ^ 3 + 102 * N ^ 2 + (valueq N) + (valuer N) + 36 * N + 2

theorem bound_orbit_dataBits_2 (N : ℕ) :
    cost_orbit_dataBits_2 N ≤ est_orbit_dataBits_2 N := by
  calc
    _ ≤ ((((0 + (((N + N) + (((0 + ((N + N) + (est_orbit_width N))) + 1) * (2 * (N + N)))) + ((N +
      N) + (est_orbit_detBits N)))) + 1) + (((N + N) + (((0 + ((N + N) + (est_orbit_width N))) + 1)
      * (2 * (N + N)))) + ((N + N) + (((N + N) + ((N + N) + (est_orbit_detBits N))) + ((((0 + ((N +
      N) + ((N + N) + (est_orbit_width N)))) + 1) * (2 * (N + N))) + (est_orbit_inputWidth_2 N))))))
      + 1) := by
      change ((((0 + (((N + N) + (((0 + ((N + N) + (cost_orbit_width N))) + 1) * (2 * (N + N)))) +
        ((N + N) + (cost_orbit_detBits N)))) + 1) + (((N + N) + (((0 + ((N + N) + (cost_orbit_width
        N))) + 1) * (2 * (N + N)))) + ((N + N) + (((N + N) + ((N + N) + (cost_orbit_detBits N))) +
        ((((0 + ((N + N) + ((N + N) + (cost_orbit_width N)))) + 1) * (2 * (N + N))) +
        (cost_orbit_inputWidth_2 N)))))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add le_rfl
        (Nat.add_le_add le_rfl (bound_orbit_width N))) le_rfl) le_rfl)) (Nat.add_le_add le_rfl
        (bound_orbit_detBits N)))) le_rfl) (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul
        (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (bound_orbit_width N)))
        le_rfl) le_rfl)) (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add le_rfl
        (Nat.add_le_add le_rfl (bound_orbit_detBits N))) (Nat.add_le_add (Nat.mul_le_mul
        (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
        (bound_orbit_width N)))) le_rfl) le_rfl) (bound_orbit_inputWidth_2 N)))))) le_rfl)
    _ = _ := by
      unfold est_orbit_width est_orbit_detBits est_orbit_inputWidth_2 est_orbit_dataBits_2
      ring

def cost_orbit_radBits_6 (N : ℕ) : ℕ :=
  Orbit.radBits (N + N) (cost_orbit_dataBits_2 N)

def est_orbit_radBits_6 (N : ℕ) : ℕ :=
  80 * N ^ 4 + 204 * N ^ 3 + 102 * N ^ 2 + (valueq N) + (valuer N) + 38 * N + 3

theorem bound_orbit_radBits_6 (N : ℕ) :
    cost_orbit_radBits_6 N ≤ est_orbit_radBits_6 N := by
  calc
    _ ≤ ((0 + ((N + N) + (est_orbit_dataBits_2 N))) + 1) := by
      change ((0 + ((N + N) + (cost_orbit_dataBits_2 N))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (bound_orbit_dataBits_2
        N))) le_rfl)
    _ = _ := by
      unfold est_orbit_dataBits_2 est_orbit_radBits_6
      ring

def cost_orbit_rangeBits_4 (N : ℕ) : ℕ :=
  Orbit.rangeBits (N + N) (cost_orbit_dataBits_2 N)

def est_orbit_rangeBits_4 (N : ℕ) : ℕ :=
  160 * N ^ 5 + 488 * N ^ 4 + 408 * N ^ 3 + 2 * (valueq N) * N + 2 * (valuer N) * N + 178 * N ^ 2 +
    (valueq N) + (valuer N) + 44 * N + 3

theorem bound_orbit_rangeBits_4 (N : ℕ) :
    cost_orbit_rangeBits_4 N ≤ est_orbit_rangeBits_4 N := by
  calc
    _ ≤ (((est_orbit_radBits_6 N) * (N + N)) + (est_orbit_radBits_6 N)) := by
      change (((cost_orbit_radBits_6 N) * (N + N)) + (cost_orbit_radBits_6 N)) ≤ _
      exact (Nat.add_le_add (Nat.mul_le_mul (bound_orbit_radBits_6 N) le_rfl) (bound_orbit_radBits_6
        N))
    _ = _ := by
      unfold est_orbit_radBits_6 est_orbit_rangeBits_4
      ring

def cost_orbit_radBits_7 (N : ℕ) : ℕ :=
  Orbit.radBits (N + N) (((cost_orbit_dataBits_2 N) + (cost_orbit_dataBits_2 N)) + 1)

def est_orbit_radBits_7 (N : ℕ) : ℕ :=
  160 * N ^ 4 + 408 * N ^ 3 + 204 * N ^ 2 + 2 * (valueq N) + 2 * (valuer N) + 74 * N + 6

theorem bound_orbit_radBits_7 (N : ℕ) :
    cost_orbit_radBits_7 N ≤ est_orbit_radBits_7 N := by
  calc
    _ ≤ ((0 + ((N + N) + (((est_orbit_dataBits_2 N) + (est_orbit_dataBits_2 N)) + 1))) + 1) := by
      change ((0 + ((N + N) + (((cost_orbit_dataBits_2 N) + (cost_orbit_dataBits_2 N)) + 1))) + 1) ≤
        _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (bound_orbit_dataBits_2 N) (bound_orbit_dataBits_2 N)) le_rfl))) le_rfl)
    _ = _ := by
      unfold est_orbit_dataBits_2 est_orbit_radBits_7
      ring

def cost_orbit_rangeBits_5 (N : ℕ) : ℕ :=
  Orbit.rangeBits (N + N) (((cost_orbit_dataBits_2 N) + (cost_orbit_dataBits_2 N)) + 1)

def est_orbit_rangeBits_5 (N : ℕ) : ℕ :=
  320 * N ^ 5 + 976 * N ^ 4 + 816 * N ^ 3 + 4 * (valueq N) * N + 4 * (valuer N) * N + 352 * N ^ 2 +
    2 * (valueq N) + 2 * (valuer N) + 86 * N + 6

theorem bound_orbit_rangeBits_5 (N : ℕ) :
    cost_orbit_rangeBits_5 N ≤ est_orbit_rangeBits_5 N := by
  calc
    _ ≤ (((est_orbit_radBits_7 N) * (N + N)) + (est_orbit_radBits_7 N)) := by
      change (((cost_orbit_radBits_7 N) * (N + N)) + (cost_orbit_radBits_7 N)) ≤ _
      exact (Nat.add_le_add (Nat.mul_le_mul (bound_orbit_radBits_7 N) le_rfl) (bound_orbit_radBits_7
        N))
    _ = _ := by
      unfold est_orbit_radBits_7 est_orbit_rangeBits_5
      ring

def cost_orbit_detBits_3 (N : ℕ) : ℕ :=
  Orbit.detBits (N + N) ((N + N) + 1) (((cost_orbit_dataBits_2 N) + (cost_orbit_dataBits_2 N)) + 1)

def est_orbit_detBits_3 (N : ℕ) : ℕ :=
  320 * N ^ 5 + 976 * N ^ 4 + 816 * N ^ 3 + 4 * (valueq N) * N + 4 * (valuer N) * N + 356 * N ^ 2 +
    2 * (valueq N) + 2 * (valuer N) + 88 * N + 6

theorem bound_orbit_detBits_3 (N : ℕ) :
    cost_orbit_detBits_3 N ≤ est_orbit_detBits_3 N := by
  calc
    _ ≤ ((((N + N) + 1) * ((N + N) + 1)) + (((N + N) + (((est_orbit_dataBits_2 N) +
      (est_orbit_dataBits_2 N)) + 1)) * ((N + N) + 1))) := by
      change ((((N + N) + 1) * ((N + N) + 1)) + (((N + N) + (((cost_orbit_dataBits_2 N) +
        (cost_orbit_dataBits_2 N)) + 1)) * ((N + N) + 1))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (bound_orbit_dataBits_2 N) (bound_orbit_dataBits_2 N)) le_rfl)) le_rfl))
    _ = _ := by
      unfold est_orbit_dataBits_2 est_orbit_detBits_3
      ring

def cost_orbit_radBits_8 (N : ℕ) : ℕ :=
  Orbit.radBits (N + N) (cost_orbit_detBits_3 N)

def est_orbit_radBits_8 (N : ℕ) : ℕ :=
  320 * N ^ 5 + 976 * N ^ 4 + 816 * N ^ 3 + 4 * (valueq N) * N + 4 * (valuer N) * N + 356 * N ^ 2 +
    2 * (valueq N) + 2 * (valuer N) + 90 * N + 7

theorem bound_orbit_radBits_8 (N : ℕ) :
    cost_orbit_radBits_8 N ≤ est_orbit_radBits_8 N := by
  calc
    _ ≤ ((0 + ((N + N) + (est_orbit_detBits_3 N))) + 1) := by
      change ((0 + ((N + N) + (cost_orbit_detBits_3 N))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (bound_orbit_detBits_3
        N))) le_rfl)
    _ = _ := by
      unfold est_orbit_detBits_3 est_orbit_radBits_8
      ring

def cost_orbit_rangeBits_6 (N : ℕ) : ℕ :=
  Orbit.rangeBits (N + N) (cost_orbit_detBits_3 N)

def est_orbit_rangeBits_6 (N : ℕ) : ℕ :=
  640 * N ^ 6 + 2272 * N ^ 5 + 2608 * N ^ 4 + 8 * (valueq N) * N ^ 2 + 8 * (valuer N) * N ^ 2 + 1528
    * N ^ 3 + 8 * (valueq N) * N + 8 * (valuer N) * N + 536 * N ^ 2 + 2 * (valueq N) + 2 * (valuer
    N) + 104 * N + 7

theorem bound_orbit_rangeBits_6 (N : ℕ) :
    cost_orbit_rangeBits_6 N ≤ est_orbit_rangeBits_6 N := by
  calc
    _ ≤ (((est_orbit_radBits_8 N) * (N + N)) + (est_orbit_radBits_8 N)) := by
      change (((cost_orbit_radBits_8 N) * (N + N)) + (cost_orbit_radBits_8 N)) ≤ _
      exact (Nat.add_le_add (Nat.mul_le_mul (bound_orbit_radBits_8 N) le_rfl) (bound_orbit_radBits_8
        N))
    _ = _ := by
      unfold est_orbit_radBits_8 est_orbit_rangeBits_6
      ring

def cost_orbit_recordBits_2 (N : ℕ) : ℕ :=
  Orbit.recordBits (N + N) (N + N) (cost_orbit_dataBits_2 N)

def est_orbit_recordBits_2 (N : ℕ) : ℕ :=
  640 * N ^ 6 + 2752 * N ^ 5 + 4072 * N ^ 4 + 8 * (valueq N) * N ^ 2 + 8 * (valuer N) * N ^ 2 + 2752
    * N ^ 3 + 14 * (valueq N) * N + 14 * (valuer N) * N + 1066 * N ^ 2 + 5 * (valueq N) + 5 *
    (valuer N) + 234 * N + 20

theorem bound_orbit_recordBits_2 (N : ℕ) :
    cost_orbit_recordBits_2 N ≤ est_orbit_recordBits_2 N := by
  calc
    _ ≤ ((((((1 + (est_orbit_rangeBits_4 N)) + 1) + (est_orbit_rangeBits_5 N)) + 1) +
      (est_orbit_rangeBits_6 N)) + 1) := by
      change ((((((1 + (cost_orbit_rangeBits_4 N)) + 1) + (cost_orbit_rangeBits_5 N)) + 1) +
        (cost_orbit_rangeBits_6 N)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add le_rfl (bound_orbit_rangeBits_4 N)) le_rfl) (bound_orbit_rangeBits_5 N))
        le_rfl) (bound_orbit_rangeBits_6 N)) le_rfl)
    _ = _ := by
      unfold est_orbit_rangeBits_4 est_orbit_rangeBits_5 est_orbit_rangeBits_6
        est_orbit_recordBits_2
      ring

def cost_orbit_scalarBits_2 (N : ℕ) : ℕ :=
  Orbit.scalarBits (N + N) (N + N) (cost_orbit_width N) (cost_orbit_dataBits_2 N)

def est_orbit_scalarBits_2 (N : ℕ) : ℕ :=
  256 * N ^ 8 + 256 * N ^ 7 + 1280 * N ^ 6 + 2880 * N ^ 5 + 4104 * N ^ 4 + 8 * (valueq N) * N ^ 2 +
    8 * (valuer N) * N ^ 2 + 2764 * N ^ 3 + 14 * (valueq N) * N + 14 * (valuer N) * N + 1096 * N ^ 2
    + 5 * (valueq N) + 5 * (valuer N) + 246 * N + 27

theorem bound_orbit_scalarBits_2 (N : ℕ) :
    cost_orbit_scalarBits_2 N ≤ est_orbit_scalarBits_2 N := by
  calc
    _ ≤ (((((est_orbit_recordBits_2 N) + (est_orbit_specBits N)) + 1) + (est_orbit_radBits_5 N)) +
      1) := by
      change (((((cost_orbit_recordBits_2 N) + (cost_orbit_specBits N)) + 1) + (cost_orbit_radBits_5
        N)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (bound_orbit_recordBits_2 N) (bound_orbit_specBits N)) le_rfl) (bound_orbit_radBits_5 N))
        le_rfl)
    _ = _ := by
      unfold est_orbit_recordBits_2 est_orbit_specBits est_orbit_radBits_5 est_orbit_scalarBits_2
      ring

def cost_orbit_phaseBits_2 (N : ℕ) : ℕ :=
  Orbit.phaseBits (N + N) (N + N) (cost_orbit_width N) (cost_orbit_inputWidth_2 N)

def est_orbit_phaseBits_2 (N : ℕ) : ℕ :=
  256 * N ^ 8 + 256 * N ^ 7 + 1280 * N ^ 6 + 2880 * N ^ 5 + 4104 * N ^ 4 + 8 * (valueq N) * N ^ 2 +
    8 * (valuer N) * N ^ 2 + 2764 * N ^ 3 + 14 * (valueq N) * N + 14 * (valuer N) * N + 1096 * N ^ 2
    + 5 * (valueq N) + 5 * (valuer N) + 246 * N + 27

theorem bound_orbit_phaseBits_2 (N : ℕ) :
    cost_orbit_phaseBits_2 N ≤ est_orbit_phaseBits_2 N := by
  exact bound_orbit_scalarBits_2 N

def cost_orbit_parameter_2 (N : ℕ) : ℕ :=
  Orbit.parameter (N + N) (cost_shortLag_trimBits N) (((N + N) * (N + N)) + ((cost_corner_liftBits
    N) + (cost_stableOrder_readBits N)))

theorem bound_orbit_parameter_2 (N : ℕ) :
    cost_orbit_parameter_2 N ≤ valuePF N := by
  calc
    _ ≤ (est_orbit_phaseBits_2 N) := by
      change (cost_orbit_phaseBits_2 N) ≤ _
      exact (bound_orbit_phaseBits_2 N)
    _ = _ := by
      unfold est_orbit_phaseBits_2 valuePF valueU valueV
      ring

end WilliamsSSE.Paper.ShortLag.Numerics
