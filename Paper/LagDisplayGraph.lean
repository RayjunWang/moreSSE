import Paper.LagDisplayQuotient
import Mathlib.Tactic.Ring

/-! # Arithmetic for the localized graph -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

def cost_comparisons_length (N : ℕ) : ℕ :=
  Comparisons.length N

def est_comparisons_length (N : ℕ) : ℕ :=
  2 * N ^ 2 + 1

theorem bound_comparisons_length (N : ℕ) :
    cost_comparisons_length N ≤ est_comparisons_length N := by
  change (((N * N) + (N * N)) + 1) ≤ _
  apply le_of_eq
  unfold est_comparisons_length
  ring

def cost_sG_cutoffAt (N : ℕ) : ℕ :=
  WilliamsSSE.SG.cutoffAt (cost_comparisons_length N)

def est_sG_cutoffAt (N : ℕ) : ℕ :=
  128 * N ^ 4 + 128 * N ^ 2 + 32

theorem bound_sG_cutoffAt (N : ℕ) :
    cost_sG_cutoffAt N ≤ est_sG_cutoffAt N := by
  calc
    _ ≤ ((32 * (est_comparisons_length N)) * (est_comparisons_length N)) := by
      change ((32 * (cost_comparisons_length N)) * (cost_comparisons_length N)) ≤ _
      exact (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (bound_comparisons_length N))
        (bound_comparisons_length N))
    _ = _ := by
      unfold est_comparisons_length est_sG_cutoffAt
      ring

def cost_comparisons_degree (N : ℕ) : ℕ :=
  Comparisons.degree N

theorem bound_comparisons_degree (N : ℕ) :
    cost_comparisons_degree N ≤ valuei N := by
  calc
    _ ≤ (est_sG_cutoffAt N) := by
      change (cost_sG_cutoffAt N) ≤ _
      exact (bound_sG_cutoffAt N)
    _ = _ := by
      unfold est_sG_cutoffAt valuei
      ring

def cost_comparisons_stateBits (N : ℕ) : ℕ :=
  Comparisons.stateBits N

theorem bound_comparisons_stateBits (N : ℕ) :
    cost_comparisons_stateBits N ≤ valueK N := by
  calc
    _ ≤ (N + ((N * N) + (((((valuei N) + 0) + 1) * (valuei N)) * N))) := by
      change (N + ((N * N) + (((((cost_comparisons_degree N) + 0) + 1) * (cost_comparisons_degree
        N)) * N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.add_le_add (Nat.add_le_add (bound_comparisons_degree N) le_rfl) le_rfl)
        (bound_comparisons_degree N)) le_rfl)))
    _ = _ := by
      unfold valueK
      ring

def cost_forms_workBits (N : ℕ) : ℕ :=
  Forms.workBits ((N + N) * (N + N)) (cost_stableOrder_qTableBits N)

def est_forms_workBits (N : ℕ) : ℕ :=
  4 * N ^ 2 + (valuec N) + 1

theorem bound_forms_workBits (N : ℕ) :
    cost_forms_workBits N ≤ est_forms_workBits N := by
  calc
    _ ≤ ((0 + (((N + N) * (N + N)) + (valuec N))) + 1) := by
      change ((0 + (((N + N) * (N + N)) + (cost_stableOrder_qTableBits N))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
        (bound_stableOrder_qTableBits N))) le_rfl)
    _ = _ := by
      unfold est_forms_workBits
      ring

def cost_corner_roomBits (N : ℕ) : ℕ :=
  Corner.roomBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_qTableBits N)
    (cost_stableOrder_imageBits_2 N)

def est_corner_roomBits (N : ℕ) : ℕ :=
  12 * N ^ 2 + 2 * (valuec N) + 2 * (valued N) + 6

theorem bound_corner_roomBits (N : ℕ) :
    cost_corner_roomBits N ≤ est_corner_roomBits N := by
  calc
    _ ≤ ((((((1 + (valued N)) + 1) + (est_forms_workBits N)) + 1) + (((N + N) * (N + N)) +
      ((est_forms_workBits N) + (valued N)))) + 1) := by
      change ((((((1 + (cost_stableOrder_imageBits_2 N)) + 1) + (cost_forms_workBits N)) + 1) + (((N
        + N) * (N + N)) + ((cost_forms_workBits N) + (cost_stableOrder_imageBits_2 N)))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add le_rfl (bound_stableOrder_imageBits_2 N)) le_rfl) (bound_forms_workBits N))
        le_rfl) (Nat.add_le_add le_rfl (Nat.add_le_add (bound_forms_workBits N)
        (bound_stableOrder_imageBits_2 N)))) le_rfl)
    _ = _ := by
      unfold est_forms_workBits est_corner_roomBits
      ring

def cost_forms_gridBits_3 (N : ℕ) : ℕ :=
  Forms.gridBits ((N + N) * (N + N)) (cost_corner_roomBits N)

def est_forms_gridBits_3 (N : ℕ) : ℕ :=
  16 * N ^ 2 + 2 * (valuec N) + 2 * (valued N) + 9

theorem bound_forms_gridBits_3 (N : ℕ) :
    cost_forms_gridBits_3 N ≤ est_forms_gridBits_3 N := by
  calc
    _ ≤ ((((1 + ((N + N) * (N + N))) + (est_corner_roomBits N)) + 1) + 1) := by
      change ((((1 + ((N + N) * (N + N))) + (cost_corner_roomBits N)) + 1) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_corner_roomBits N))
        le_rfl) le_rfl)
    _ = _ := by
      unfold est_corner_roomBits est_forms_gridBits_3
      ring

def cost_forms_capBits (N : ℕ) : ℕ :=
  Forms.capBits ((N + N) * (N + N)) (cost_corner_roomBits N)

def est_forms_capBits (N : ℕ) : ℕ :=
  64 * N ^ 4 + 8 * (valuec N) * N ^ 2 + 8 * (valued N) * N ^ 2 + 60 * N ^ 2 + 4 * (valuec N) + 4 *
    (valued N) + 13

theorem bound_forms_capBits (N : ℕ) :
    cost_forms_capBits N ≤ est_forms_capBits N := by
  calc
    _ ≤ ((1 + ((est_forms_gridBits_3 N) * ((N + N) * (N + N)))) + ((est_corner_roomBits N) +
      (est_corner_roomBits N))) := by
      change ((1 + ((cost_forms_gridBits_3 N) * ((N + N) * (N + N)))) + ((cost_corner_roomBits N) +
        (cost_corner_roomBits N))) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul (bound_forms_gridBits_3 N)
        le_rfl)) (Nat.add_le_add (bound_corner_roomBits N) (bound_corner_roomBits N)))
    _ = _ := by
      unfold est_forms_gridBits_3 est_corner_roomBits est_forms_capBits
      ring

def cost_forms_traceBits_2 (N : ℕ) : ℕ :=
  Forms.traceBits ((N + N) * (N + N)) (cost_stableOrder_qTableBits N)

def est_forms_traceBits_2 (N : ℕ) : ℕ :=
  8 * N ^ 2 + 2 * (valuec N)

theorem bound_forms_traceBits_2 (N : ℕ) :
    cost_forms_traceBits_2 N ≤ est_forms_traceBits_2 N := by
  calc
    _ ≤ (((N + N) * (N + N)) + (((N + N) * (N + N)) + ((valuec N) + (valuec N)))) := by
      change (((N + N) * (N + N)) + (((N + N) * (N + N)) + ((cost_stableOrder_qTableBits N) +
        (cost_stableOrder_qTableBits N)))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add
        (bound_stableOrder_qTableBits N) (bound_stableOrder_qTableBits N))))
    _ = _ := by
      unfold est_forms_traceBits_2
      ring

def cost_forms_gridBits_4 (N : ℕ) : ℕ :=
  Forms.gridBits ((N + N) * (N + N)) (cost_forms_traceBits_2 N)

def est_forms_gridBits_4 (N : ℕ) : ℕ :=
  12 * N ^ 2 + 2 * (valuec N) + 3

theorem bound_forms_gridBits_4 (N : ℕ) :
    cost_forms_gridBits_4 N ≤ est_forms_gridBits_4 N := by
  calc
    _ ≤ ((((1 + ((N + N) * (N + N))) + (est_forms_traceBits_2 N)) + 1) + 1) := by
      change ((((1 + ((N + N) * (N + N))) + (cost_forms_traceBits_2 N)) + 1) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_forms_traceBits_2 N))
        le_rfl) le_rfl)
    _ = _ := by
      unfold est_forms_traceBits_2 est_forms_gridBits_4
      ring

def cost_forms_dualBits (N : ℕ) : ℕ :=
  Forms.dualBits ((N + N) * (N + N)) (cost_stableOrder_qTableBits N)

def est_forms_dualBits (N : ℕ) : ℕ :=
  48 * N ^ 4 + 8 * (valuec N) * N ^ 2 + 12 * N ^ 2 + 1

theorem bound_forms_dualBits (N : ℕ) :
    cost_forms_dualBits N ≤ est_forms_dualBits N := by
  calc
    _ ≤ (1 + ((est_forms_gridBits_4 N) * ((N + N) * (N + N)))) := by
      change (1 + ((cost_forms_gridBits_4 N) * ((N + N) * (N + N)))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.mul_le_mul (bound_forms_gridBits_4 N) le_rfl))
    _ = _ := by
      unfold est_forms_gridBits_4 est_forms_dualBits
      ring

def cost_forms_limitBits (N : ℕ) : ℕ :=
  Forms.limitBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_qTableBits N)

theorem bound_forms_limitBits (N : ℕ) :
    cost_forms_limitBits N ≤ valueL N := by
  calc
    _ ≤ ((((((1 + ((N + N) * (N + N))) + 1) + (est_forms_workBits N)) + 1) + (((((N + N) * (N + N))
      + ((N + N) * (N + N))) + (est_forms_dualBits N)) + ((est_forms_workBits N) + ((2 * ((N + N) *
      (N + N))) + (est_forms_workBits N))))) + 1) := by
      change ((((((1 + ((N + N) * (N + N))) + 1) + (cost_forms_workBits N)) + 1) + (((((N + N) * (N
        + N)) + ((N + N) * (N + N))) + (cost_forms_dualBits N)) + ((cost_forms_workBits N) + ((2 *
        ((N + N) * (N + N))) + (cost_forms_workBits N))))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_forms_workBits N)) le_rfl) (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_forms_dualBits N)) (Nat.add_le_add (bound_forms_workBits N) (Nat.add_le_add le_rfl
        (bound_forms_workBits N))))) le_rfl)
    _ = _ := by
      unfold est_forms_workBits est_forms_dualBits valueL values
      ring

def cost_forms_sizeBits (N : ℕ) : ℕ :=
  Forms.sizeBits ((N + N) * (N + N)) (cost_forms_limitBits N) 1

def est_forms_sizeBits (N : ℕ) : ℕ :=
  8 * (valueL N) * N ^ 2 + 28 * N ^ 2 + (valueL N) + 3

theorem bound_forms_sizeBits (N : ℕ) :
    cost_forms_sizeBits N ≤ est_forms_sizeBits N := by
  calc
    _ ≤ (((valueL N) + ((((N + N) * (N + N)) + 1) + ((((3 + (valueL N)) * 2) * ((N + N) * (N + N)))
      + 1))) + 1) := by
      change (((cost_forms_limitBits N) + ((((N + N) * (N + N)) + 1) + ((((3 + (cost_forms_limitBits
        N)) * 2) * ((N + N) * (N + N))) + 1))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (bound_forms_limitBits N) (Nat.add_le_add le_rfl
        (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add le_rfl
        (bound_forms_limitBits N)) le_rfl) le_rfl) le_rfl))) le_rfl)
    _ = _ := by
      unfold est_forms_sizeBits
      ring

def cost_forms_gridBits_5 (N : ℕ) : ℕ :=
  Forms.gridBits ((N + N) * (N + N)) (cost_forms_sizeBits N)

def est_forms_gridBits_5 (N : ℕ) : ℕ :=
  8 * (valueL N) * N ^ 2 + 32 * N ^ 2 + (valueL N) + 6

theorem bound_forms_gridBits_5 (N : ℕ) :
    cost_forms_gridBits_5 N ≤ est_forms_gridBits_5 N := by
  calc
    _ ≤ ((((1 + ((N + N) * (N + N))) + (est_forms_sizeBits N)) + 1) + 1) := by
      change ((((1 + ((N + N) * (N + N))) + (cost_forms_sizeBits N)) + 1) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_forms_sizeBits N)) le_rfl)
        le_rfl)
    _ = _ := by
      unfold est_forms_sizeBits est_forms_gridBits_5
      ring

def cost_forms_capBits_2 (N : ℕ) : ℕ :=
  Forms.capBits ((N + N) * (N + N)) (cost_forms_sizeBits N)

def est_forms_capBits_2 (N : ℕ) : ℕ :=
  32 * (valueL N) * N ^ 4 + 128 * N ^ 4 + 20 * (valueL N) * N ^ 2 + 80 * N ^ 2 + 2 * (valueL N) + 7

theorem bound_forms_capBits_2 (N : ℕ) :
    cost_forms_capBits_2 N ≤ est_forms_capBits_2 N := by
  calc
    _ ≤ ((1 + ((est_forms_gridBits_5 N) * ((N + N) * (N + N)))) + ((est_forms_sizeBits N) +
      (est_forms_sizeBits N))) := by
      change ((1 + ((cost_forms_gridBits_5 N) * ((N + N) * (N + N)))) + ((cost_forms_sizeBits N) +
        (cost_forms_sizeBits N))) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul (bound_forms_gridBits_5 N)
        le_rfl)) (Nat.add_le_add (bound_forms_sizeBits N) (bound_forms_sizeBits N)))
    _ = _ := by
      unfold est_forms_gridBits_5 est_forms_sizeBits est_forms_capBits_2
      ring

def cost_local_transitionBits (N : ℕ) : ℕ :=
  Local.transitionBits ((N + N) * (N + N)) (cost_forms_limitBits N) 1

def est_local_transitionBits (N : ℕ) : ℕ :=
  32 * (valueL N) * N ^ 4 + 128 * N ^ 4 + 20 * (valueL N) * N ^ 2 + 80 * N ^ 2 + 2 * (valueL N) + 7

theorem bound_local_transitionBits (N : ℕ) :
    cost_local_transitionBits N ≤ est_local_transitionBits N := by
  exact bound_forms_capBits_2 N

def cost_local_roomBits (N : ℕ) : ℕ :=
  Local.roomBits ((N + N) * (N + N)) (cost_forms_limitBits N) (cost_stableOrder_minorBits N)

theorem bound_local_roomBits (N : ℕ) :
    cost_local_roomBits N ≤ valuew N := by
  calc
    _ ≤ (((((((((valueL N) + 1) + 1) + (valuej N)) + 1) + (est_local_transitionBits N)) + 1) + (((N
      + N) * (N + N)) + ((valuej N) + (est_local_transitionBits N)))) + 1) := by
      change (((((((((cost_forms_limitBits N) + 1) + 1) + (cost_stableOrder_minorBits N)) + 1) +
        (cost_local_transitionBits N)) + 1) + (((N + N) * (N + N)) + ((cost_stableOrder_minorBits N)
        + (cost_local_transitionBits N)))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound_forms_limitBits N) le_rfl) le_rfl)
        (bound_stableOrder_minorBits N)) le_rfl) (bound_local_transitionBits N)) le_rfl)
        (Nat.add_le_add le_rfl (Nat.add_le_add (bound_stableOrder_minorBits N)
        (bound_local_transitionBits N)))) le_rfl)
    _ = _ := by
      unfold est_local_transitionBits valuew values
      ring

def cost_forms_gridBits_6 (N : ℕ) : ℕ :=
  Forms.gridBits ((N + N) * (N + N)) (cost_local_roomBits N)

def est_forms_gridBits_6 (N : ℕ) : ℕ :=
  4 * N ^ 2 + (valuew N) + 3

theorem bound_forms_gridBits_6 (N : ℕ) :
    cost_forms_gridBits_6 N ≤ est_forms_gridBits_6 N := by
  calc
    _ ≤ ((((1 + ((N + N) * (N + N))) + (valuew N)) + 1) + 1) := by
      change ((((1 + ((N + N) * (N + N))) + (cost_local_roomBits N)) + 1) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_local_roomBits N)) le_rfl)
        le_rfl)
    _ = _ := by
      unfold est_forms_gridBits_6
      ring

def cost_forms_capBits_3 (N : ℕ) : ℕ :=
  Forms.capBits ((N + N) * (N + N)) (cost_local_roomBits N)

def est_forms_capBits_3 (N : ℕ) : ℕ :=
  16 * N ^ 4 + 4 * (valuew N) * N ^ 2 + 12 * N ^ 2 + 2 * (valuew N) + 1

theorem bound_forms_capBits_3 (N : ℕ) :
    cost_forms_capBits_3 N ≤ est_forms_capBits_3 N := by
  calc
    _ ≤ ((1 + ((est_forms_gridBits_6 N) * ((N + N) * (N + N)))) + ((valuew N) + (valuew N))) := by
      change ((1 + ((cost_forms_gridBits_6 N) * ((N + N) * (N + N)))) + ((cost_local_roomBits N) +
        (cost_local_roomBits N))) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul (bound_forms_gridBits_6 N)
        le_rfl)) (Nat.add_le_add (bound_local_roomBits N) (bound_local_roomBits N)))
    _ = _ := by
      unfold est_forms_gridBits_6 est_forms_capBits_3
      ring

def cost_local_envelopeBits (N : ℕ) : ℕ :=
  Local.envelopeBits ((N + N) * (N + N)) (cost_forms_limitBits N) (cost_stableOrder_minorBits N)
    (cost_forms_capBits N)

theorem bound_local_envelopeBits (N : ℕ) :
    cost_local_envelopeBits N ≤ valueW N := by
  calc
    _ ≤ ((((((1 + (est_forms_capBits N)) + 1) + (est_local_transitionBits N)) + 1) +
      (est_forms_capBits_3 N)) + 1) := by
      change ((((((1 + (cost_forms_capBits N)) + 1) + (cost_local_transitionBits N)) + 1) +
        (cost_forms_capBits_3 N)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add le_rfl (bound_forms_capBits N)) le_rfl) (bound_local_transitionBits N))
        le_rfl) (bound_forms_capBits_3 N)) le_rfl)
    _ = _ := by
      unfold est_forms_capBits est_local_transitionBits est_forms_capBits_3 valueW values
      ring

def cost_forms_sizeBits_2 (N : ℕ) : ℕ :=
  Forms.sizeBits ((N + N) * (N + N)) (cost_forms_limitBits N) (cost_local_envelopeBits N)

def est_forms_sizeBits_2 (N : ℕ) : ℕ :=
  8 * (valueL N) * N ^ 2 + 28 * N ^ 2 + (valueL N) + (valueW N) + 2

theorem bound_forms_sizeBits_2 (N : ℕ) :
    cost_forms_sizeBits_2 N ≤ est_forms_sizeBits_2 N := by
  calc
    _ ≤ (((valueL N) + ((((N + N) * (N + N)) + 1) + ((((3 + (valueL N)) * 2) * ((N + N) * (N + N)))
      + (valueW N)))) + 1) := by
      change (((cost_forms_limitBits N) + ((((N + N) * (N + N)) + 1) + ((((3 + (cost_forms_limitBits
        N)) * 2) * ((N + N) * (N + N))) + (cost_local_envelopeBits N)))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (bound_forms_limitBits N) (Nat.add_le_add le_rfl
        (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add le_rfl
        (bound_forms_limitBits N)) le_rfl) le_rfl) (bound_local_envelopeBits N)))) le_rfl)
    _ = _ := by
      unfold est_forms_sizeBits_2
      ring

def cost_forms_gridBits_7 (N : ℕ) : ℕ :=
  Forms.gridBits ((N + N) * (N + N)) (cost_forms_sizeBits_2 N)

def est_forms_gridBits_7 (N : ℕ) : ℕ :=
  8 * (valueL N) * N ^ 2 + 32 * N ^ 2 + (valueL N) + (valueW N) + 5

theorem bound_forms_gridBits_7 (N : ℕ) :
    cost_forms_gridBits_7 N ≤ est_forms_gridBits_7 N := by
  calc
    _ ≤ ((((1 + ((N + N) * (N + N))) + (est_forms_sizeBits_2 N)) + 1) + 1) := by
      change ((((1 + ((N + N) * (N + N))) + (cost_forms_sizeBits_2 N)) + 1) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_forms_sizeBits_2 N))
        le_rfl) le_rfl)
    _ = _ := by
      unfold est_forms_sizeBits_2 est_forms_gridBits_7
      ring

def cost_forms_capBits_4 (N : ℕ) : ℕ :=
  Forms.capBits ((N + N) * (N + N)) (cost_forms_sizeBits_2 N)

def est_forms_capBits_4 (N : ℕ) : ℕ :=
  32 * (valueL N) * N ^ 4 + 128 * N ^ 4 + 20 * (valueL N) * N ^ 2 + 4 * (valueW N) * N ^ 2 + 76 * N
    ^ 2 + 2 * (valueL N) + 2 * (valueW N) + 5

theorem bound_forms_capBits_4 (N : ℕ) :
    cost_forms_capBits_4 N ≤ est_forms_capBits_4 N := by
  calc
    _ ≤ ((1 + ((est_forms_gridBits_7 N) * ((N + N) * (N + N)))) + ((est_forms_sizeBits_2 N) +
      (est_forms_sizeBits_2 N))) := by
      change ((1 + ((cost_forms_gridBits_7 N) * ((N + N) * (N + N)))) + ((cost_forms_sizeBits_2 N) +
        (cost_forms_sizeBits_2 N))) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul (bound_forms_gridBits_7 N)
        le_rfl)) (Nat.add_le_add (bound_forms_sizeBits_2 N) (bound_forms_sizeBits_2 N)))
    _ = _ := by
      unfold est_forms_gridBits_7 est_forms_sizeBits_2 est_forms_capBits_4
      ring

def cost_local_transitionBits_2 (N : ℕ) : ℕ :=
  Local.transitionBits ((N + N) * (N + N)) (cost_forms_limitBits N) (cost_local_envelopeBits N)

def est_local_transitionBits_2 (N : ℕ) : ℕ :=
  32 * (valueL N) * N ^ 4 + 128 * N ^ 4 + 20 * (valueL N) * N ^ 2 + 4 * (valueW N) * N ^ 2 + 76 * N
    ^ 2 + 2 * (valueL N) + 2 * (valueW N) + 5

theorem bound_local_transitionBits_2 (N : ℕ) :
    cost_local_transitionBits_2 N ≤ est_local_transitionBits_2 N := by
  exact bound_forms_capBits_4 N

def cost_local_totalBits (N : ℕ) : ℕ :=
  Local.totalBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_minorBits N)
    (cost_forms_capBits N) (cost_stableOrder_qTableBits N)

def est_local_totalBits (N : ℕ) : ℕ :=
  32 * (valueL N) * N ^ 4 + 128 * N ^ 4 + 20 * (valueL N) * N ^ 2 + 4 * (valueW N) * N ^ 2 + 76 * N
    ^ 2 + 2 * (valueL N) + 3 * (valueW N) + 6

theorem bound_local_totalBits (N : ℕ) :
    cost_local_totalBits N ≤ est_local_totalBits N := by
  calc
    _ ≤ (((valueW N) + (est_local_transitionBits_2 N)) + 1) := by
      change (((cost_local_envelopeBits N) + (cost_local_transitionBits_2 N)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (bound_local_envelopeBits N)
        (bound_local_transitionBits_2 N)) le_rfl)
    _ = _ := by
      unfold est_local_transitionBits_2 est_local_totalBits
      ring

def cost_corner_graphBits (N : ℕ) : ℕ :=
  Corner.graphBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_qTableBits N)
    (cost_stableOrder_imageBits_2 N) (cost_stableOrder_minorBits N)

theorem bound_corner_graphBits (N : ℕ) :
    cost_corner_graphBits N ≤ valueg N := by
  calc
    _ ≤ (est_local_totalBits N) := by
      change (cost_local_totalBits N) ≤ _
      exact (bound_local_totalBits N)
    _ = _ := by
      unfold est_local_totalBits valueg values
      ring

def cost_corner_allowance (N : ℕ) : ℕ :=
  Corner.allowance ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_qTableBits N)
    (cost_stableOrder_imageBits_2 N) (cost_stableOrder_minorBits N)

theorem bound_corner_allowance (N : ℕ) :
    cost_corner_allowance N ≤ valueZ N := by
  calc
    _ ≤ ((valueg N) + (valuej N)) := by
      change ((cost_corner_graphBits N) + (cost_stableOrder_minorBits N)) ≤ _
      exact (Nat.add_le_add (bound_corner_graphBits N) (bound_stableOrder_minorBits N))
    _ = _ := by
      unfold valueZ
      ring

end WilliamsSSE.Paper.ShortLag.Numerics
