import Paper.LagDisplay
import Mathlib.Tactic.Ring

/-! # Arithmetic for the input, the order and projection -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

def cost_stableOrder_powerBits (N : ℕ) : ℕ :=
  StableOrder.powerBits N N (1 + N)

def est_stableOrder_powerBits (N : ℕ) : ℕ :=
  2 * N ^ 2 + 3 * N + 1

theorem bound_stableOrder_powerBits (N : ℕ) :
    cost_stableOrder_powerBits N ≤ est_stableOrder_powerBits N := by
  change ((((N + N) + 0) + 1) * (1 + N)) ≤ _
  apply le_of_eq
  unfold est_stableOrder_powerBits
  ring

def cost_shortLag_trimBits (N : ℕ) : ℕ :=
  ShortLag.trimBits N N

def est_shortLag_trimBits (N : ℕ) : ℕ :=
  2 * N ^ 2 + 3 * N + 1

theorem bound_shortLag_trimBits (N : ℕ) :
    cost_shortLag_trimBits N ≤ est_shortLag_trimBits N := by
  exact bound_stableOrder_powerBits N

def cost_shortLag_periodBits (N : ℕ) : ℕ :=
  ShortLag.periodBits N

def est_shortLag_periodBits (N : ℕ) : ℕ :=
  N ^ 2 + 3 * N + 2

theorem bound_shortLag_periodBits (N : ℕ) :
    cost_shortLag_periodBits N ≤ est_shortLag_periodBits N := by
  change (((N + 1) * (N + 1)) + (N + 1)) ≤ _
  apply le_of_eq
  unfold est_shortLag_periodBits
  ring

def cost_stableOrder_powerBits_2 (N : ℕ) : ℕ :=
  StableOrder.powerBits (N + N) (cost_shortLag_trimBits N) (((((N + N) * (N + N)) + 1) + (((N + N) *
    (N + N)) + 1)) + 1)

def est_stableOrder_powerBits_2 (N : ℕ) : ℕ :=
  16 * N ^ 4 + 40 * N ^ 3 + 22 * N ^ 2 + 15 * N + 6

theorem bound_stableOrder_powerBits_2 (N : ℕ) :
    cost_stableOrder_powerBits_2 N ≤ est_stableOrder_powerBits_2 N := by
  calc
    _ ≤ (((((N + N) + (est_shortLag_trimBits N)) + 0) + 1) * (((((N + N) * (N + N)) + 1) + (((N + N)
      * (N + N)) + 1)) + 1)) := by
      change (((((N + N) + (cost_shortLag_trimBits N)) + 0) + 1) * (((((N + N) * (N + N)) + 1) +
        (((N + N) * (N + N)) + 1)) + 1)) ≤ _
      exact (Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_shortLag_trimBits N)) le_rfl) le_rfl) le_rfl)
    _ = _ := by
      unfold est_shortLag_trimBits est_stableOrder_powerBits_2
      ring

def cost_stableOrder_minorBits (N : ℕ) : ℕ :=
  StableOrder.minorBits (N + N) (cost_shortLag_trimBits N)

theorem bound_stableOrder_minorBits (N : ℕ) :
    cost_stableOrder_minorBits N ≤ valuej N := by
  calc
    _ ≤ (((N + N) + (est_stableOrder_powerBits_2 N)) * (N + N)) := by
      change (((N + N) + (cost_stableOrder_powerBits_2 N)) * (N + N)) ≤ _
      exact (Nat.mul_le_mul (Nat.add_le_add le_rfl (bound_stableOrder_powerBits_2 N)) le_rfl)
    _ = _ := by
      unfold est_stableOrder_powerBits_2 valuej
      ring

def cost_stableOrder_testsBits (N : ℕ) : ℕ :=
  StableOrder.testsBits (N + N) (cost_shortLag_trimBits N)

def est_stableOrder_testsBits (N : ℕ) : ℕ :=
  4 * N ^ 2 + 10 * N + 4

theorem bound_stableOrder_testsBits (N : ℕ) :
    cost_stableOrder_testsBits N ≤ est_stableOrder_testsBits N := by
  calc
    _ ≤ ((((((N + N) + (est_shortLag_trimBits N)) + ((N + N) + (est_shortLag_trimBits N))) + 1) + 0)
      + 1) := by
      change ((((((N + N) + (cost_shortLag_trimBits N)) + ((N + N) + (cost_shortLag_trimBits N))) +
        1) + 0) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_shortLag_trimBits N)) (Nat.add_le_add le_rfl (bound_shortLag_trimBits N))) le_rfl)
        le_rfl) le_rfl)
    _ = _ := by
      unfold est_shortLag_trimBits est_stableOrder_testsBits
      ring

def cost_pivot_inverseBits (N : ℕ) : ℕ :=
  Pivot.inverseBits (((N + N) * (N + N)) + ((N + N) * (N + N))) ((cost_stableOrder_testsBits N) + 0)

def est_pivot_inverseBits (N : ℕ) : ℕ :=
  96 * N ^ 4 + 80 * N ^ 3 + 48 * N ^ 2

theorem bound_pivot_inverseBits (N : ℕ) :
    cost_pivot_inverseBits N ≤ est_pivot_inverseBits N := by
  calc
    _ ≤ ((((N + N) * (N + N)) + ((N + N) * (N + N))) + ((((N + N) * (N + N)) + ((N + N) * (N + N)))
      + (((((N + N) * (N + N)) + ((N + N) * (N + N))) + ((est_stableOrder_testsBits N) + 0)) * (((N
      + N) * (N + N)) + ((N + N) * (N + N)))))) := by
      change ((((N + N) * (N + N)) + ((N + N) * (N + N))) + ((((N + N) * (N + N)) + ((N + N) * (N +
        N))) + (((((N + N) * (N + N)) + ((N + N) * (N + N))) + ((cost_stableOrder_testsBits N) + 0))
        * (((N + N) * (N + N)) + ((N + N) * (N + N)))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.add_le_add le_rfl
        (Nat.add_le_add (bound_stableOrder_testsBits N) le_rfl)) le_rfl)))
    _ = _ := by
      unfold est_stableOrder_testsBits est_pivot_inverseBits
      ring

def cost_elimination_sizeBits (N : ℕ) : ℕ :=
  Elimination.sizeBits ((N + N) * (N + N)) (((N + N) * (N + N)) + ((N + N) * (N + N))) 0
    (cost_pivot_inverseBits N) ((cost_stableOrder_testsBits N) + 0)

def est_elimination_sizeBits (N : ℕ) : ℕ :=
  96 * N ^ 4 + 80 * N ^ 3 + 64 * N ^ 2 + 10 * N + 4

theorem bound_elimination_sizeBits (N : ℕ) :
    cost_elimination_sizeBits N ≤ est_elimination_sizeBits N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((((N + N) * (N + N)) + ((N + N) * (N + N))) +
      (((est_pivot_inverseBits N) + ((est_stableOrder_testsBits N) + 0)) + 0))) := by
      change (((N + N) * (N + N)) + ((((N + N) * (N + N)) + ((N + N) * (N + N))) +
        (((cost_pivot_inverseBits N) + ((cost_stableOrder_testsBits N) + 0)) + 0))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add
        (bound_pivot_inverseBits N) (Nat.add_le_add (bound_stableOrder_testsBits N) le_rfl))
        le_rfl)))
    _ = _ := by
      unfold est_pivot_inverseBits est_stableOrder_testsBits est_elimination_sizeBits
      ring

def cost_elimination_costBits (N : ℕ) : ℕ :=
  Elimination.costBits ((N + N) * (N + N)) (((N + N) * (N + N)) + ((N + N) * (N + N)))
    (cost_stableOrder_testsBits N) 0 (((((N + N) * (N + N)) + ((N + N) * (N + N))) +
    ((cost_stableOrder_testsBits N) + 0)) * (((N + N) * (N + N)) + ((N + N) * (N + N))))
    (cost_pivot_inverseBits N)

def est_elimination_costBits (N : ℕ) : ℕ :=
  192 * N ^ 4 + 160 * N ^ 3 + 96 * N ^ 2 + 10 * N + 5

theorem bound_elimination_costBits (N : ℕ) :
    cost_elimination_costBits N ≤ est_elimination_costBits N := by
  calc
    _ ≤ ((((((((N + N) * (N + N)) + ((N + N) * (N + N))) + ((est_stableOrder_testsBits N) + 0)) *
      (((N + N) * (N + N)) + ((N + N) * (N + N)))) + 0) + (est_elimination_sizeBits N)) + 1) := by
      change ((((((((N + N) * (N + N)) + ((N + N) * (N + N))) + ((cost_stableOrder_testsBits N) +
        0)) * (((N + N) * (N + N)) + ((N + N) * (N + N)))) + 0) + (cost_elimination_sizeBits N)) +
        1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add le_rfl
        (Nat.add_le_add (bound_stableOrder_testsBits N) le_rfl)) le_rfl) le_rfl)
        (bound_elimination_sizeBits N)) le_rfl)
    _ = _ := by
      unfold est_stableOrder_testsBits est_elimination_sizeBits est_elimination_costBits
      ring

def cost_elimination_smallBits (N : ℕ) : ℕ :=
  Elimination.smallBits ((N + N) * (N + N)) (((N + N) * (N + N)) + ((N + N) * (N + N)))
    (cost_stableOrder_testsBits N) 0

def est_elimination_smallBits (N : ℕ) : ℕ :=
  192 * N ^ 4 + 160 * N ^ 3 + 96 * N ^ 2 + 10 * N + 5

theorem bound_elimination_smallBits (N : ℕ) :
    cost_elimination_smallBits N ≤ est_elimination_smallBits N := by
  exact bound_elimination_costBits N

def cost_stableOrder_orderBits (N : ℕ) : ℕ :=
  StableOrder.orderBits (N + N) (cost_shortLag_trimBits N)

def est_stableOrder_orderBits (N : ℕ) : ℕ :=
  192 * N ^ 4 + 160 * N ^ 3 + 96 * N ^ 2 + 10 * N + 5

theorem bound_stableOrder_orderBits (N : ℕ) :
    cost_stableOrder_orderBits N ≤ est_stableOrder_orderBits N := by
  exact bound_elimination_smallBits N

def cost_stableOrder_basisBits (N : ℕ) : ℕ :=
  StableOrder.basisBits (N + N) ((N + N) * (N + N)) (cost_shortLag_trimBits N)

theorem bound_stableOrder_basisBits (N : ℕ) :
    cost_stableOrder_basisBits N ≤ valueB N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((valuej N) + (est_stableOrder_orderBits N))) := by
      change (((N + N) * (N + N)) + ((cost_stableOrder_minorBits N) + (cost_stableOrder_orderBits
        N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_stableOrder_minorBits N)
        (bound_stableOrder_orderBits N)))
    _ = _ := by
      unfold est_stableOrder_orderBits valueB
      ring

def cost_stableOrder_mulBits (N : ℕ) : ℕ :=
  StableOrder.mulBits (N + N) (cost_stableOrder_basisBits N) (cost_stableOrder_basisBits N)

def est_stableOrder_mulBits (N : ℕ) : ℕ :=
  2 * (valueB N) + 2 * N

theorem bound_stableOrder_mulBits (N : ℕ) :
    cost_stableOrder_mulBits N ≤ est_stableOrder_mulBits N := by
  calc
    _ ≤ ((N + N) + ((valueB N) + (valueB N))) := by
      change ((N + N) + ((cost_stableOrder_basisBits N) + (cost_stableOrder_basisBits N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_stableOrder_basisBits N)
        (bound_stableOrder_basisBits N)))
    _ = _ := by
      unfold est_stableOrder_mulBits
      ring

def cost_forms_gridBits (N : ℕ) : ℕ :=
  Forms.gridBits ((N + N) * (N + N)) (cost_stableOrder_basisBits N)

def est_forms_gridBits (N : ℕ) : ℕ :=
  4 * N ^ 2 + (valueB N) + 3

theorem bound_forms_gridBits (N : ℕ) :
    cost_forms_gridBits N ≤ est_forms_gridBits N := by
  calc
    _ ≤ ((((1 + ((N + N) * (N + N))) + (valueB N)) + 1) + 1) := by
      change ((((1 + ((N + N) * (N + N))) + (cost_stableOrder_basisBits N)) + 1) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_stableOrder_basisBits N))
        le_rfl) le_rfl)
    _ = _ := by
      unfold est_forms_gridBits
      ring

def cost_stableOrder_coeffBits (N : ℕ) : ℕ :=
  StableOrder.coeffBits ((N + N) * (N + N)) (cost_stableOrder_basisBits N) (cost_stableOrder_mulBits
    N)

def est_stableOrder_coeffBits (N : ℕ) : ℕ :=
  16 * N ^ 4 + 4 * (valueB N) * N ^ 2 + 12 * N ^ 2 + 2 * (valueB N) + 2 * N + 1

theorem bound_stableOrder_coeffBits (N : ℕ) :
    cost_stableOrder_coeffBits N ≤ est_stableOrder_coeffBits N := by
  calc
    _ ≤ ((1 + ((est_forms_gridBits N) * ((N + N) * (N + N)))) + (est_stableOrder_mulBits N)) := by
      change ((1 + ((cost_forms_gridBits N) * ((N + N) * (N + N)))) + (cost_stableOrder_mulBits N))
        ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul (bound_forms_gridBits N) le_rfl))
        (bound_stableOrder_mulBits N))
    _ = _ := by
      unfold est_forms_gridBits est_stableOrder_mulBits est_stableOrder_coeffBits
      ring

def cost_stableOrder_tableBits (N : ℕ) : ℕ :=
  StableOrder.tableBits (N + N) ((N + N) * (N + N)) (cost_shortLag_trimBits N)

theorem bound_stableOrder_tableBits (N : ℕ) :
    cost_stableOrder_tableBits N ≤ valuea N := by
  calc
    _ ≤ (est_stableOrder_coeffBits N) := by
      change (cost_stableOrder_coeffBits N) ≤ _
      exact (bound_stableOrder_coeffBits N)
    _ = _ := by
      unfold est_stableOrder_coeffBits valuea values
      ring

def cost_pivot_inverseBits_2 (N : ℕ) : ℕ :=
  Pivot.inverseBits (N + N) (cost_stableOrder_powerBits_2 N)

def est_pivot_inverseBits_2 (N : ℕ) : ℕ :=
  32 * N ^ 5 + 80 * N ^ 4 + 44 * N ^ 3 + 34 * N ^ 2 + 16 * N

theorem bound_pivot_inverseBits_2 (N : ℕ) :
    cost_pivot_inverseBits_2 N ≤ est_pivot_inverseBits_2 N := by
  calc
    _ ≤ ((N + N) + ((N + N) + (((N + N) + (est_stableOrder_powerBits_2 N)) * (N + N)))) := by
      change ((N + N) + ((N + N) + (((N + N) + (cost_stableOrder_powerBits_2 N)) * (N + N)))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.add_le_add le_rfl
        (bound_stableOrder_powerBits_2 N)) le_rfl)))
    _ = _ := by
      unfold est_stableOrder_powerBits_2 est_pivot_inverseBits_2
      ring

def cost_stableOrder_powerBits_3 (N : ℕ) : ℕ :=
  StableOrder.powerBits (N + N) (cost_shortLag_trimBits N) (((N + N) * (N + N)) + 1)

def est_stableOrder_powerBits_3 (N : ℕ) : ℕ :=
  8 * N ^ 4 + 20 * N ^ 3 + 10 * N ^ 2 + 5 * N + 2

theorem bound_stableOrder_powerBits_3 (N : ℕ) :
    cost_stableOrder_powerBits_3 N ≤ est_stableOrder_powerBits_3 N := by
  calc
    _ ≤ (((((N + N) + (est_shortLag_trimBits N)) + 0) + 1) * (((N + N) * (N + N)) + 1)) := by
      change (((((N + N) + (cost_shortLag_trimBits N)) + 0) + 1) * (((N + N) * (N + N)) + 1)) ≤ _
      exact (Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (bound_shortLag_trimBits N)) le_rfl) le_rfl) le_rfl)
    _ = _ := by
      unfold est_shortLag_trimBits est_stableOrder_powerBits_3
      ring

def cost_stableOrder_mulBits_2 (N : ℕ) : ℕ :=
  StableOrder.mulBits (N + N) (cost_stableOrder_powerBits_3 N) (cost_pivot_inverseBits_2 N)

def est_stableOrder_mulBits_2 (N : ℕ) : ℕ :=
  32 * N ^ 5 + 88 * N ^ 4 + 64 * N ^ 3 + 44 * N ^ 2 + 23 * N + 2

theorem bound_stableOrder_mulBits_2 (N : ℕ) :
    cost_stableOrder_mulBits_2 N ≤ est_stableOrder_mulBits_2 N := by
  calc
    _ ≤ ((N + N) + ((est_stableOrder_powerBits_3 N) + (est_pivot_inverseBits_2 N))) := by
      change ((N + N) + ((cost_stableOrder_powerBits_3 N) + (cost_pivot_inverseBits_2 N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_stableOrder_powerBits_3 N)
        (bound_pivot_inverseBits_2 N)))
    _ = _ := by
      unfold est_stableOrder_powerBits_3 est_pivot_inverseBits_2 est_stableOrder_mulBits_2
      ring

def cost_stableOrder_mulBits_3 (N : ℕ) : ℕ :=
  StableOrder.mulBits (N + N) (cost_stableOrder_mulBits_2 N) (cost_stableOrder_powerBits_3 N)

def est_stableOrder_mulBits_3 (N : ℕ) : ℕ :=
  32 * N ^ 5 + 96 * N ^ 4 + 84 * N ^ 3 + 54 * N ^ 2 + 30 * N + 4

theorem bound_stableOrder_mulBits_3 (N : ℕ) :
    cost_stableOrder_mulBits_3 N ≤ est_stableOrder_mulBits_3 N := by
  calc
    _ ≤ ((N + N) + ((est_stableOrder_mulBits_2 N) + (est_stableOrder_powerBits_3 N))) := by
      change ((N + N) + ((cost_stableOrder_mulBits_2 N) + (cost_stableOrder_powerBits_3 N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_stableOrder_mulBits_2 N)
        (bound_stableOrder_powerBits_3 N)))
    _ = _ := by
      unfold est_stableOrder_mulBits_2 est_stableOrder_powerBits_3 est_stableOrder_mulBits_3
      ring

def cost_stableOrder_inverseBits (N : ℕ) : ℕ :=
  StableOrder.inverseBits (N + N) (cost_shortLag_trimBits N)

def est_stableOrder_inverseBits (N : ℕ) : ℕ :=
  32 * N ^ 5 + 96 * N ^ 4 + 84 * N ^ 3 + 54 * N ^ 2 + 30 * N + 4

theorem bound_stableOrder_inverseBits (N : ℕ) :
    cost_stableOrder_inverseBits N ≤ est_stableOrder_inverseBits N := by
  exact bound_stableOrder_mulBits_3 N

def cost_stableOrder_mulBits_4 (N : ℕ) : ℕ :=
  StableOrder.mulBits (N + N) (cost_shortLag_trimBits N) (cost_stableOrder_inverseBits N)

def est_stableOrder_mulBits_4 (N : ℕ) : ℕ :=
  32 * N ^ 5 + 96 * N ^ 4 + 84 * N ^ 3 + 56 * N ^ 2 + 35 * N + 5

theorem bound_stableOrder_mulBits_4 (N : ℕ) :
    cost_stableOrder_mulBits_4 N ≤ est_stableOrder_mulBits_4 N := by
  calc
    _ ≤ ((N + N) + ((est_shortLag_trimBits N) + (est_stableOrder_inverseBits N))) := by
      change ((N + N) + ((cost_shortLag_trimBits N) + (cost_stableOrder_inverseBits N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_shortLag_trimBits N)
        (bound_stableOrder_inverseBits N)))
    _ = _ := by
      unfold est_shortLag_trimBits est_stableOrder_inverseBits est_stableOrder_mulBits_4
      ring

def cost_stableOrder_projectionBits (N : ℕ) : ℕ :=
  StableOrder.projectionBits (N + N) (cost_shortLag_trimBits N)

theorem bound_stableOrder_projectionBits (N : ℕ) :
    cost_stableOrder_projectionBits N ≤ valuep N := by
  calc
    _ ≤ (est_stableOrder_mulBits_4 N) := by
      change (cost_stableOrder_mulBits_4 N) ≤ _
      exact (bound_stableOrder_mulBits_4 N)
    _ = _ := by
      unfold est_stableOrder_mulBits_4 valuep
      ring

end WilliamsSSE.Paper.ShortLag.Numerics
