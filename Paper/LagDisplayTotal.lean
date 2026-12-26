import Paper.LagDisplayFactors
import Mathlib.Tactic.Ring

/-! # Arithmetic for the final lag bound -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

def cost_corner_elapsedBits (N : ℕ) : ℕ :=
  Corner.elapsedBits (N + N) ((N + N) * (N + N)) (cost_shortLag_trimBits N)
    (cost_stableOrder_readBits N) (cost_corner_liftBits N) (cost_corner_pathBits N)
    (cost_stableOrder_idBits N) (cost_corner_precisionBits N)

def est_corner_elapsedBits (N : ℕ) : ℕ :=
  (valueF N) + (valueS N) + (valuet N) + 2

theorem bound_corner_elapsedBits (N : ℕ) :
    cost_corner_elapsedBits N ≤ est_corner_elapsedBits N := by
  calc
    _ ≤ (((valueS N) + ((((valuet N) + 0) + 1) + (valueF N))) + 1) := by
      change (((cost_orbit_polynomial N) + ((((cost_corner_pathBits N) + 0) + 1) +
        (cost_orbit_polynomial_2 N))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (bound_orbit_polynomial N) (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (bound_corner_pathBits N) le_rfl) le_rfl)
        (bound_orbit_polynomial_2 N))) le_rfl)
    _ = _ := by
      unfold est_corner_elapsedBits
      ring

def cost_corner_durationBits (N : ℕ) : ℕ :=
  Corner.durationBits (N + N) ((N + N) * (N + N)) ((N + N) * (N + N)) ((N + N) * (N + N))
    (cost_stableOrder_tableBits N) (cost_stableOrder_idBits N) (cost_stableOrder_minorBits N)
    (cost_stableOrder_sectionBits N) (cost_shortLag_trimBits N) (cost_stableOrder_readBits N)
    (cost_stableOrder_coverBits N) (cost_stableOrder_qTableBits N) (cost_stableOrder_imageBits_2 N)
    N (N + (cost_comparisons_stateBits N)) (((N + N) * (N + N)) + 1)

theorem bound_corner_durationBits (N : ℕ) :
    cost_corner_durationBits N ≤ valueJ N := by
  calc
    _ ≤ (est_corner_elapsedBits N) := by
      change (cost_corner_elapsedBits N) ≤ _
      exact (bound_corner_elapsedBits N)
    _ = _ := by
      unfold est_corner_elapsedBits valueJ
      ring

def cost_corner_timeBits (N : ℕ) : ℕ :=
  Corner.timeBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_corner_allowance N)

def est_corner_timeBits (N : ℕ) : ℕ :=
  8 * N ^ 2 + (valueZ N) + (valuey N) + 2

theorem bound_corner_timeBits (N : ℕ) :
    cost_corner_timeBits N ≤ est_corner_timeBits N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((((N + N) * (N + N)) + (valueZ N)) + (((1 + (valuey N)) + 0) + 1)))
      := by
      change (((N + N) * (N + N)) + ((((N + N) * (N + N)) + (cost_corner_allowance N)) + (((1 +
        (cost_forms_tupleBits N)) + 0) + 1))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add le_rfl (bound_corner_allowance
        N)) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_forms_tupleBits N))
        le_rfl) le_rfl)))
    _ = _ := by
      unfold est_corner_timeBits
      ring

def cost_corner_costBits (N : ℕ) : ℕ :=
  Corner.costBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_corner_allowance N) (N +
    (cost_comparisons_stateBits N)) (((N + N) * (N + N)) + 1)

theorem bound_corner_costBits (N : ℕ) :
    cost_corner_costBits N ≤ valueT N := by
  calc
    _ ≤ ((((N + (valueK N)) + 0) + 1) + ((1 + (((N + N) * (N + N)) + 1)) + (est_corner_timeBits N)))
      := by
      change ((((N + (cost_comparisons_stateBits N)) + 0) + 1) + ((1 + (((N + N) * (N + N)) + 1)) +
        (cost_corner_timeBits N))) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_comparisons_stateBits N)) le_rfl) le_rfl) (Nat.add_le_add le_rfl
        (bound_corner_timeBits N)))
    _ = _ := by
      unfold est_corner_timeBits valueT values
      ring

def cost_corner_seBits (N : ℕ) : ℕ :=
  Corner.seBits (cost_shortLag_periodBits N) (((N + N) * (N + N)) + 1) (cost_corner_costBits N)
    (cost_corner_durationBits N)

def est_corner_seBits (N : ℕ) : ℕ :=
  9 * N ^ 2 + 2 * (valueJ N) + 2 * (valueT N) + 3 * N + 11

theorem bound_corner_seBits (N : ℕ) :
    cost_corner_seBits N ≤ est_corner_seBits N := by
  calc
    _ ≤ ((est_shortLag_periodBits N) + (((((((((((N + N) * (N + N)) + 1) + (valueT N)) + 1) +
      (valueJ N)) + 1) + 0) + 1) + (((((((((N + N) * (N + N)) + 1) + (valueT N)) + 1) + (valueJ N))
      + 1) + 0) + 1)) + 1)) := by
      change ((cost_shortLag_periodBits N) + (((((((((((N + N) * (N + N)) + 1) +
        (cost_corner_costBits N)) + 1) + (cost_corner_durationBits N)) + 1) + 0) + 1) + (((((((((N +
        N) * (N + N)) + 1) + (cost_corner_costBits N)) + 1) + (cost_corner_durationBits N)) + 1) +
        0) + 1)) + 1)) ≤ _
      exact (Nat.add_le_add (bound_shortLag_periodBits N) (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add le_rfl (bound_corner_costBits N)) le_rfl) (bound_corner_durationBits N))
        le_rfl) le_rfl) le_rfl) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add le_rfl (bound_corner_costBits N)) le_rfl)
        (bound_corner_durationBits N)) le_rfl) le_rfl) le_rfl)) le_rfl))
    _ = _ := by
      unfold est_shortLag_periodBits est_corner_seBits
      ring

def cost_corner_lagBits (N : ℕ) : ℕ :=
  Corner.lagBits (N + N) ((N + N) * (N + N)) ((N + N) * (N + N)) ((N + N) * (N + N))
    (cost_stableOrder_tableBits N) (cost_stableOrder_idBits N) (cost_stableOrder_minorBits N)
    (cost_stableOrder_sectionBits N) (cost_shortLag_trimBits N) (cost_stableOrder_readBits N)
    (cost_stableOrder_coverBits N) (cost_stableOrder_qTableBits N) (cost_stableOrder_imageBits_2 N)
    N (N + (cost_comparisons_stateBits N)) (((N + N) * (N + N)) + 1) (cost_shortLag_periodBits N)
    (((N + N) * (N + N)) + 1)

def est_corner_lagBits (N : ℕ) : ℕ :=
  9 * N ^ 2 + 2 * (valueJ N) + 2 * (valueT N) + 3 * N + 11

theorem bound_corner_lagBits (N : ℕ) :
    cost_corner_lagBits N ≤ est_corner_lagBits N := by
  exact bound_corner_seBits N

def cost_stableOrder_logicalBits (N : ℕ) : ℕ :=
  StableOrder.logicalBits (N + N) N N ((N + N) * (N + N)) ((N + N) * (N + N)) ((N + N) * (N + N))
    (cost_stableOrder_tableBits N) (cost_stableOrder_idBits N) (cost_stableOrder_minorBits N)
    (cost_shortLag_trimBits N) (cost_stableOrder_readBits N) (cost_shortLag_periodBits N) (((N + N)
    * (N + N)) + 1)

def est_stableOrder_logicalBits (N : ℕ) : ℕ :=
  9 * N ^ 2 + 2 * (valueJ N) + 2 * (valueT N) + 3 * N + 11

theorem bound_stableOrder_logicalBits (N : ℕ) :
    cost_stableOrder_logicalBits N ≤ est_stableOrder_logicalBits N := by
  exact bound_corner_lagBits N

def cost_stableOrder_rawBits (N : ℕ) : ℕ :=
  StableOrder.rawBits (N + N) N N ((N + N) * (N + N)) ((N + N) * (N + N)) ((N + N) * (N + N))
    (cost_shortLag_trimBits N) (cost_shortLag_periodBits N)

def est_stableOrder_rawBits (N : ℕ) : ℕ :=
  9 * N ^ 2 + 2 * (valueJ N) + 2 * (valueT N) + 3 * N + 11

theorem bound_stableOrder_rawBits (N : ℕ) :
    cost_stableOrder_rawBits N ≤ est_stableOrder_rawBits N := by
  exact bound_stableOrder_logicalBits N

def cost_shortLag_liveBits (N : ℕ) : ℕ :=
  ShortLag.liveBits N (cost_shortLag_trimBits N)

def est_shortLag_liveBits (N : ℕ) : ℕ :=
  9 * N ^ 2 + 2 * (valueJ N) + 2 * (valueT N) + 3 * N + 11

theorem bound_shortLag_liveBits (N : ℕ) :
    cost_shortLag_liveBits N ≤ est_shortLag_liveBits N := by
  exact bound_stableOrder_rawBits N

def cost_shortLag_bits (N : ℕ) : ℕ :=
  ShortLag.bits N N

def est_shortLag_bits (N : ℕ) : ℕ :=
  9 * N ^ 2 + 2 * (valueJ N) + 2 * (valueT N) + 5 * N + 13

theorem bound_shortLag_bits (N : ℕ) :
    cost_shortLag_bits N ≤ est_shortLag_bits N := by
  calc
    _ ≤ ((N + (((est_shortLag_liveBits N) + N) + 1)) + 1) := by
      change ((N + (((cost_shortLag_liveBits N) + N) + 1)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add
        (bound_shortLag_liveBits N) le_rfl) le_rfl)) le_rfl)
    _ = _ := by
      unfold est_shortLag_liveBits est_shortLag_bits
      ring

def cost_shortLag_polynomial (N : ℕ) : ℕ :=
  ShortLag.polynomial N

theorem bound_shortLag_polynomial (N : ℕ) :
    cost_shortLag_polynomial N ≤ valueE N := by
  calc
    _ ≤ (est_shortLag_bits N) := by
      change (cost_shortLag_bits N) ≤ _
      exact (bound_shortLag_bits N)
    _ = _ := by
      unfold est_shortLag_bits valueE
      ring

/-- The collected polynomial dominates the actual cost, including
the one predecessor that is rounded up in the inverse series. -/
theorem display (N : ℕ) : polynomial N ≤ valueE N :=
  bound_shortLag_polynomial N

/-- This chain passes through all the displayed arithmetic estimates. -/
theorem display_bound (N : ℕ) : polynomial N ≤ 2^64 * (N+1)^34 := by
  have h := Majorant.Upper.le (checkE N)
  rw [rowE_value] at h
  exact (display N).trans (h.trans (Nat.mul_le_mul_right _
    (by decide : (10030921056644911421 : ℕ) ≤ 2^64)))

end WilliamsSSE.Paper.ShortLag.Numerics
