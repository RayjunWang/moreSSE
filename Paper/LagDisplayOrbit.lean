import Paper.LagDisplayPath
import Mathlib.Tactic.Ring

/-! # Arithmetic for the orbit parameters -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

def cost_orbit_dataBits (N : ℕ) : ℕ :=
  Orbit.dataBits (N + N) (N + N) (cost_orbit_width N) (cost_orbit_inputWidth N) ((N + N) +
    (cost_orbit_detBits N))

def est_orbit_dataBits (N : ℕ) : ℕ :=
  80 * N ^ 4 + 204 * N ^ 3 + 102 * N ^ 2 + (valueb N) + (valuer N) + 36 * N + (valuez N) + 3

theorem bound_orbit_dataBits (N : ℕ) :
    cost_orbit_dataBits N ≤ est_orbit_dataBits N := by
  calc
    _ ≤ ((((0 + (((N + N) + (((0 + ((N + N) + (est_orbit_width N))) + 1) * (2 * (N + N)))) + ((N +
      N) + (est_orbit_detBits N)))) + 1) + (((N + N) + (((0 + ((N + N) + (est_orbit_width N))) + 1)
      * (2 * (N + N)))) + ((N + N) + (((N + N) + ((N + N) + (est_orbit_detBits N))) + ((((0 + ((N +
      N) + ((N + N) + (est_orbit_width N)))) + 1) * (2 * (N + N))) + (est_orbit_inputWidth N)))))) +
      1) := by
      change ((((0 + (((N + N) + (((0 + ((N + N) + (cost_orbit_width N))) + 1) * (2 * (N + N)))) +
        ((N + N) + (cost_orbit_detBits N)))) + 1) + (((N + N) + (((0 + ((N + N) + (cost_orbit_width
        N))) + 1) * (2 * (N + N)))) + ((N + N) + (((N + N) + ((N + N) + (cost_orbit_detBits N))) +
        ((((0 + ((N + N) + ((N + N) + (cost_orbit_width N)))) + 1) * (2 * (N + N))) +
        (cost_orbit_inputWidth N)))))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add le_rfl
        (Nat.add_le_add le_rfl (bound_orbit_width N))) le_rfl) le_rfl)) (Nat.add_le_add le_rfl
        (bound_orbit_detBits N)))) le_rfl) (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul
        (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (bound_orbit_width N)))
        le_rfl) le_rfl)) (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add le_rfl
        (Nat.add_le_add le_rfl (bound_orbit_detBits N))) (Nat.add_le_add (Nat.mul_le_mul
        (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
        (bound_orbit_width N)))) le_rfl) le_rfl) (bound_orbit_inputWidth N)))))) le_rfl)
    _ = _ := by
      unfold est_orbit_width est_orbit_detBits est_orbit_inputWidth est_orbit_dataBits
      ring

def cost_orbit_radBits (N : ℕ) : ℕ :=
  Orbit.radBits (N + N) (cost_orbit_dataBits N)

def est_orbit_radBits (N : ℕ) : ℕ :=
  80 * N ^ 4 + 204 * N ^ 3 + 102 * N ^ 2 + (valueb N) + (valuer N) + 38 * N + (valuez N) + 4

theorem bound_orbit_radBits (N : ℕ) :
    cost_orbit_radBits N ≤ est_orbit_radBits N := by
  calc
    _ ≤ ((0 + ((N + N) + (est_orbit_dataBits N))) + 1) := by
      change ((0 + ((N + N) + (cost_orbit_dataBits N))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (bound_orbit_dataBits N)))
        le_rfl)
    _ = _ := by
      unfold est_orbit_dataBits est_orbit_radBits
      ring

def cost_orbit_rangeBits (N : ℕ) : ℕ :=
  Orbit.rangeBits (N + N) (cost_orbit_dataBits N)

def est_orbit_rangeBits (N : ℕ) : ℕ :=
  160 * N ^ 5 + 488 * N ^ 4 + 408 * N ^ 3 + 2 * (valueb N) * N + 2 * (valuer N) * N + 178 * N ^ 2 +
    2 * N * (valuez N) + (valueb N) + (valuer N) + 46 * N + (valuez N) + 4

theorem bound_orbit_rangeBits (N : ℕ) :
    cost_orbit_rangeBits N ≤ est_orbit_rangeBits N := by
  calc
    _ ≤ (((est_orbit_radBits N) * (N + N)) + (est_orbit_radBits N)) := by
      change (((cost_orbit_radBits N) * (N + N)) + (cost_orbit_radBits N)) ≤ _
      exact (Nat.add_le_add (Nat.mul_le_mul (bound_orbit_radBits N) le_rfl) (bound_orbit_radBits N))
    _ = _ := by
      unfold est_orbit_radBits est_orbit_rangeBits
      ring

def cost_orbit_radBits_2 (N : ℕ) : ℕ :=
  Orbit.radBits (N + N) (((cost_orbit_dataBits N) + (cost_orbit_dataBits N)) + 1)

def est_orbit_radBits_2 (N : ℕ) : ℕ :=
  160 * N ^ 4 + 408 * N ^ 3 + 204 * N ^ 2 + 2 * (valueb N) + 2 * (valuer N) + 74 * N + 2 * (valuez
    N) + 8

theorem bound_orbit_radBits_2 (N : ℕ) :
    cost_orbit_radBits_2 N ≤ est_orbit_radBits_2 N := by
  calc
    _ ≤ ((0 + ((N + N) + (((est_orbit_dataBits N) + (est_orbit_dataBits N)) + 1))) + 1) := by
      change ((0 + ((N + N) + (((cost_orbit_dataBits N) + (cost_orbit_dataBits N)) + 1))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (bound_orbit_dataBits N) (bound_orbit_dataBits N)) le_rfl))) le_rfl)
    _ = _ := by
      unfold est_orbit_dataBits est_orbit_radBits_2
      ring

def cost_orbit_rangeBits_2 (N : ℕ) : ℕ :=
  Orbit.rangeBits (N + N) (((cost_orbit_dataBits N) + (cost_orbit_dataBits N)) + 1)

def est_orbit_rangeBits_2 (N : ℕ) : ℕ :=
  320 * N ^ 5 + 976 * N ^ 4 + 816 * N ^ 3 + 4 * (valueb N) * N + 4 * (valuer N) * N + 352 * N ^ 2 +
    4 * N * (valuez N) + 2 * (valueb N) + 2 * (valuer N) + 90 * N + 2 * (valuez N) + 8

theorem bound_orbit_rangeBits_2 (N : ℕ) :
    cost_orbit_rangeBits_2 N ≤ est_orbit_rangeBits_2 N := by
  calc
    _ ≤ (((est_orbit_radBits_2 N) * (N + N)) + (est_orbit_radBits_2 N)) := by
      change (((cost_orbit_radBits_2 N) * (N + N)) + (cost_orbit_radBits_2 N)) ≤ _
      exact (Nat.add_le_add (Nat.mul_le_mul (bound_orbit_radBits_2 N) le_rfl) (bound_orbit_radBits_2
        N))
    _ = _ := by
      unfold est_orbit_radBits_2 est_orbit_rangeBits_2
      ring

def cost_orbit_detBits_2 (N : ℕ) : ℕ :=
  Orbit.detBits (N + N) ((N + N) + 1) (((cost_orbit_dataBits N) + (cost_orbit_dataBits N)) + 1)

def est_orbit_detBits_2 (N : ℕ) : ℕ :=
  320 * N ^ 5 + 976 * N ^ 4 + 816 * N ^ 3 + 4 * (valueb N) * N + 4 * (valuer N) * N + 356 * N ^ 2 +
    4 * N * (valuez N) + 2 * (valueb N) + 2 * (valuer N) + 92 * N + 2 * (valuez N) + 8

theorem bound_orbit_detBits_2 (N : ℕ) :
    cost_orbit_detBits_2 N ≤ est_orbit_detBits_2 N := by
  calc
    _ ≤ ((((N + N) + 1) * ((N + N) + 1)) + (((N + N) + (((est_orbit_dataBits N) +
      (est_orbit_dataBits N)) + 1)) * ((N + N) + 1))) := by
      change ((((N + N) + 1) * ((N + N) + 1)) + (((N + N) + (((cost_orbit_dataBits N) +
        (cost_orbit_dataBits N)) + 1)) * ((N + N) + 1))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (bound_orbit_dataBits N) (bound_orbit_dataBits N)) le_rfl)) le_rfl))
    _ = _ := by
      unfold est_orbit_dataBits est_orbit_detBits_2
      ring

def cost_orbit_radBits_3 (N : ℕ) : ℕ :=
  Orbit.radBits (N + N) (cost_orbit_detBits_2 N)

def est_orbit_radBits_3 (N : ℕ) : ℕ :=
  320 * N ^ 5 + 976 * N ^ 4 + 816 * N ^ 3 + 4 * (valueb N) * N + 4 * (valuer N) * N + 356 * N ^ 2 +
    4 * N * (valuez N) + 2 * (valueb N) + 2 * (valuer N) + 94 * N + 2 * (valuez N) + 9

theorem bound_orbit_radBits_3 (N : ℕ) :
    cost_orbit_radBits_3 N ≤ est_orbit_radBits_3 N := by
  calc
    _ ≤ ((0 + ((N + N) + (est_orbit_detBits_2 N))) + 1) := by
      change ((0 + ((N + N) + (cost_orbit_detBits_2 N))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (bound_orbit_detBits_2
        N))) le_rfl)
    _ = _ := by
      unfold est_orbit_detBits_2 est_orbit_radBits_3
      ring

def cost_orbit_rangeBits_3 (N : ℕ) : ℕ :=
  Orbit.rangeBits (N + N) (cost_orbit_detBits_2 N)

def est_orbit_rangeBits_3 (N : ℕ) : ℕ :=
  640 * N ^ 6 + 2272 * N ^ 5 + 2608 * N ^ 4 + 8 * (valueb N) * N ^ 2 + 8 * (valuer N) * N ^ 2 + 1528
    * N ^ 3 + 8 * N ^ 2 * (valuez N) + 8 * (valueb N) * N + 8 * (valuer N) * N + 544 * N ^ 2 + 8 * N
    * (valuez N) + 2 * (valueb N) + 2 * (valuer N) + 112 * N + 2 * (valuez N) + 9

theorem bound_orbit_rangeBits_3 (N : ℕ) :
    cost_orbit_rangeBits_3 N ≤ est_orbit_rangeBits_3 N := by
  calc
    _ ≤ (((est_orbit_radBits_3 N) * (N + N)) + (est_orbit_radBits_3 N)) := by
      change (((cost_orbit_radBits_3 N) * (N + N)) + (cost_orbit_radBits_3 N)) ≤ _
      exact (Nat.add_le_add (Nat.mul_le_mul (bound_orbit_radBits_3 N) le_rfl) (bound_orbit_radBits_3
        N))
    _ = _ := by
      unfold est_orbit_radBits_3 est_orbit_rangeBits_3
      ring

def cost_orbit_recordBits (N : ℕ) : ℕ :=
  Orbit.recordBits (N + N) (N + N) (cost_orbit_dataBits N)

def est_orbit_recordBits (N : ℕ) : ℕ :=
  640 * N ^ 6 + 2752 * N ^ 5 + 4072 * N ^ 4 + 8 * (valueb N) * N ^ 2 + 8 * (valuer N) * N ^ 2 + 2752
    * N ^ 3 + 8 * N ^ 2 * (valuez N) + 14 * (valueb N) * N + 14 * (valuer N) * N + 1074 * N ^ 2 + 14
    * N * (valuez N) + 5 * (valueb N) + 5 * (valuer N) + 248 * N + 5 * (valuez N) + 25

theorem bound_orbit_recordBits (N : ℕ) :
    cost_orbit_recordBits N ≤ est_orbit_recordBits N := by
  calc
    _ ≤ ((((((1 + (est_orbit_rangeBits N)) + 1) + (est_orbit_rangeBits_2 N)) + 1) +
      (est_orbit_rangeBits_3 N)) + 1) := by
      change ((((((1 + (cost_orbit_rangeBits N)) + 1) + (cost_orbit_rangeBits_2 N)) + 1) +
        (cost_orbit_rangeBits_3 N)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add le_rfl (bound_orbit_rangeBits N)) le_rfl) (bound_orbit_rangeBits_2 N))
        le_rfl) (bound_orbit_rangeBits_3 N)) le_rfl)
    _ = _ := by
      unfold est_orbit_rangeBits est_orbit_rangeBits_2 est_orbit_rangeBits_3 est_orbit_recordBits
      ring

def cost_orbit_radBits_4 (N : ℕ) : ℕ :=
  Orbit.radBits (((N + N) * (N + N)) * ((N + N) * (N + N))) ((((cost_orbit_width N) +
    (cost_orbit_width N)) + ((cost_orbit_width N) + (cost_orbit_width N))) + 1)

def est_orbit_radBits_4 (N : ℕ) : ℕ :=
  16 * N ^ 4 + 16 * N ^ 3 + 40 * N ^ 2 + 8 * N + 2

theorem bound_orbit_radBits_4 (N : ℕ) :
    cost_orbit_radBits_4 N ≤ est_orbit_radBits_4 N := by
  calc
    _ ≤ ((0 + ((((N + N) * (N + N)) * ((N + N) * (N + N))) + ((((est_orbit_width N) +
      (est_orbit_width N)) + ((est_orbit_width N) + (est_orbit_width N))) + 1))) + 1) := by
      change ((0 + ((((N + N) * (N + N)) * ((N + N) * (N + N))) + ((((cost_orbit_width N) +
        (cost_orbit_width N)) + ((cost_orbit_width N) + (cost_orbit_width N))) + 1))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (bound_orbit_width N) (bound_orbit_width N)) (Nat.add_le_add
        (bound_orbit_width N) (bound_orbit_width N))) le_rfl))) le_rfl)
    _ = _ := by
      unfold est_orbit_width est_orbit_radBits_4
      ring

def cost_orbit_radBits_5 (N : ℕ) : ℕ :=
  Orbit.radBits (N + N) (cost_orbit_width N)

def est_orbit_radBits_5 (N : ℕ) : ℕ :=
  4 * N ^ 3 + 10 * N ^ 2 + 4 * N + 1

theorem bound_orbit_radBits_5 (N : ℕ) :
    cost_orbit_radBits_5 N ≤ est_orbit_radBits_5 N := by
  calc
    _ ≤ ((0 + ((N + N) + (est_orbit_width N))) + 1) := by
      change ((0 + ((N + N) + (cost_orbit_width N))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (bound_orbit_width N)))
        le_rfl)
    _ = _ := by
      unfold est_orbit_width est_orbit_radBits_5
      ring

def cost_orbit_specBits (N : ℕ) : ℕ :=
  Orbit.specBits (N + N) (N + N) (cost_orbit_width N)

def est_orbit_specBits (N : ℕ) : ℕ :=
  256 * N ^ 8 + 256 * N ^ 7 + 640 * N ^ 6 + 128 * N ^ 5 + 32 * N ^ 4 + 8 * N ^ 3 + 20 * N ^ 2 + 8 *
    N + 4

theorem bound_orbit_specBits (N : ℕ) :
    cost_orbit_specBits N ≤ est_orbit_specBits N := by
  calc
    _ ≤ ((2 + ((est_orbit_radBits_4 N) * (((N + N) * (N + N)) * ((N + N) * (N + N))))) +
      ((est_orbit_radBits_5 N) * 2)) := by
      change ((2 + ((cost_orbit_radBits_4 N) * (((N + N) * (N + N)) * ((N + N) * (N + N))))) +
        ((cost_orbit_radBits_5 N) * 2)) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul (bound_orbit_radBits_4 N)
        le_rfl)) (Nat.mul_le_mul (bound_orbit_radBits_5 N) le_rfl))
    _ = _ := by
      unfold est_orbit_radBits_4 est_orbit_radBits_5 est_orbit_specBits
      ring

def cost_orbit_scalarBits (N : ℕ) : ℕ :=
  Orbit.scalarBits (N + N) (N + N) (cost_orbit_width N) (cost_orbit_dataBits N)

def est_orbit_scalarBits (N : ℕ) : ℕ :=
  256 * N ^ 8 + 256 * N ^ 7 + 1280 * N ^ 6 + 2880 * N ^ 5 + 4104 * N ^ 4 + 8 * (valueb N) * N ^ 2 +
    8 * (valuer N) * N ^ 2 + 2764 * N ^ 3 + 8 * N ^ 2 * (valuez N) + 14 * (valueb N) * N + 14 *
    (valuer N) * N + 1104 * N ^ 2 + 14 * N * (valuez N) + 5 * (valueb N) + 5 * (valuer N) + 260 * N
    + 5 * (valuez N) + 32

theorem bound_orbit_scalarBits (N : ℕ) :
    cost_orbit_scalarBits N ≤ est_orbit_scalarBits N := by
  calc
    _ ≤ (((((est_orbit_recordBits N) + (est_orbit_specBits N)) + 1) + (est_orbit_radBits_5 N)) + 1)
      := by
      change (((((cost_orbit_recordBits N) + (cost_orbit_specBits N)) + 1) + (cost_orbit_radBits_5
        N)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound_orbit_recordBits
        N) (bound_orbit_specBits N)) le_rfl) (bound_orbit_radBits_5 N)) le_rfl)
    _ = _ := by
      unfold est_orbit_recordBits est_orbit_specBits est_orbit_radBits_5 est_orbit_scalarBits
      ring

def cost_orbit_phaseBits (N : ℕ) : ℕ :=
  Orbit.phaseBits (N + N) (N + N) (cost_orbit_width N) (cost_orbit_inputWidth N)

def est_orbit_phaseBits (N : ℕ) : ℕ :=
  256 * N ^ 8 + 256 * N ^ 7 + 1280 * N ^ 6 + 2880 * N ^ 5 + 4104 * N ^ 4 + 8 * (valueb N) * N ^ 2 +
    8 * (valuer N) * N ^ 2 + 2764 * N ^ 3 + 8 * N ^ 2 * (valuez N) + 14 * (valueb N) * N + 14 *
    (valuer N) * N + 1104 * N ^ 2 + 14 * N * (valuez N) + 5 * (valueb N) + 5 * (valuer N) + 260 * N
    + 5 * (valuez N) + 32

theorem bound_orbit_phaseBits (N : ℕ) :
    cost_orbit_phaseBits N ≤ est_orbit_phaseBits N := by
  exact bound_orbit_scalarBits N

def cost_orbit_parameter (N : ℕ) : ℕ :=
  Orbit.parameter (N + N) (cost_shortLag_trimBits N) (((N + N) * (N + N)) +
    ((((cost_stableOrder_idBits N) + (cost_corner_precisionBits N)) + 1) +
    (cost_stableOrder_readBits N)))

theorem bound_orbit_parameter (N : ℕ) :
    cost_orbit_parameter N ≤ valuePS N := by
  calc
    _ ≤ (est_orbit_phaseBits N) := by
      change (cost_orbit_phaseBits N) ≤ _
      exact (bound_orbit_phaseBits N)
    _ = _ := by
      unfold est_orbit_phaseBits valuePS valueU valueV
      ring

end WilliamsSSE.Paper.ShortLag.Numerics
