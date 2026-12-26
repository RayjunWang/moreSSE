import Paper.LagDisplayOrder
import Mathlib.Tactic.Ring

/-! # Arithmetic for the semisimple quotient -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

def cost_stableOrder_mulBits_5 (N : ℕ) : ℕ :=
  StableOrder.mulBits (N + N) (cost_stableOrder_projectionBits N) 0

def est_stableOrder_mulBits_5 (N : ℕ) : ℕ :=
  (valuep N) + 2 * N

theorem bound_stableOrder_mulBits_5 (N : ℕ) :
    cost_stableOrder_mulBits_5 N ≤ est_stableOrder_mulBits_5 N := by
  calc
    _ ≤ ((N + N) + ((valuep N) + 0)) := by
      change ((N + N) + ((cost_stableOrder_projectionBits N) + 0)) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_stableOrder_projectionBits N) le_rfl))
    _ = _ := by
      unfold est_stableOrder_mulBits_5
      ring

def cost_stableOrder_coeffBits_2 (N : ℕ) : ℕ :=
  StableOrder.coeffBits ((N + N) * (N + N)) (cost_stableOrder_basisBits N)
    (cost_stableOrder_mulBits_5 N)

def est_stableOrder_coeffBits_2 (N : ℕ) : ℕ :=
  16 * N ^ 4 + 4 * (valueB N) * N ^ 2 + 12 * N ^ 2 + (valuep N) + 2 * N + 1

theorem bound_stableOrder_coeffBits_2 (N : ℕ) :
    cost_stableOrder_coeffBits_2 N ≤ est_stableOrder_coeffBits_2 N := by
  calc
    _ ≤ ((1 + ((est_forms_gridBits N) * ((N + N) * (N + N)))) + (est_stableOrder_mulBits_5 N)) := by
      change ((1 + ((cost_forms_gridBits N) * ((N + N) * (N + N)))) + (cost_stableOrder_mulBits_5
        N)) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul (bound_forms_gridBits N) le_rfl))
        (bound_stableOrder_mulBits_5 N))
    _ = _ := by
      unfold est_forms_gridBits est_stableOrder_mulBits_5 est_stableOrder_coeffBits_2
      ring

def cost_stableOrder_idBits (N : ℕ) : ℕ :=
  StableOrder.idBits (N + N) ((N + N) * (N + N)) (cost_shortLag_trimBits N)

theorem bound_stableOrder_idBits (N : ℕ) :
    cost_stableOrder_idBits N ≤ valueb N := by
  calc
    _ ≤ (est_stableOrder_coeffBits_2 N) := by
      change (cost_stableOrder_coeffBits_2 N) ≤ _
      exact (bound_stableOrder_coeffBits_2 N)
    _ = _ := by
      unfold est_stableOrder_coeffBits_2 valueb values
      ring

def cost_stableOrder_mulBits_6 (N : ℕ) : ℕ :=
  StableOrder.mulBits (N + N) (cost_stableOrder_projectionBits N) (cost_stableOrder_basisBits N)

def est_stableOrder_mulBits_6 (N : ℕ) : ℕ :=
  (valueB N) + (valuep N) + 2 * N

theorem bound_stableOrder_mulBits_6 (N : ℕ) :
    cost_stableOrder_mulBits_6 N ≤ est_stableOrder_mulBits_6 N := by
  calc
    _ ≤ ((N + N) + ((valuep N) + (valueB N))) := by
      change ((N + N) + ((cost_stableOrder_projectionBits N) + (cost_stableOrder_basisBits N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_stableOrder_projectionBits N)
        (bound_stableOrder_basisBits N)))
    _ = _ := by
      unfold est_stableOrder_mulBits_6
      ring

def cost_stableOrder_readBits (N : ℕ) : ℕ :=
  StableOrder.readBits (N + N) ((N + N) * (N + N)) (cost_shortLag_trimBits N)

theorem bound_stableOrder_readBits (N : ℕ) :
    cost_stableOrder_readBits N ≤ valuer N := by
  calc
    _ ≤ (est_stableOrder_mulBits_6 N) := by
      change (cost_stableOrder_mulBits_6 N) ≤ _
      exact (bound_stableOrder_mulBits_6 N)
    _ = _ := by
      unfold est_stableOrder_mulBits_6 valuer
      ring

def cost_forms_traceBits (N : ℕ) : ℕ :=
  Forms.traceBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N)

def est_forms_traceBits (N : ℕ) : ℕ :=
  8 * N ^ 2 + 2 * (valuea N)

theorem bound_forms_traceBits (N : ℕ) :
    cost_forms_traceBits N ≤ est_forms_traceBits N := by
  calc
    _ ≤ (((N + N) * (N + N)) + (((N + N) * (N + N)) + ((valuea N) + (valuea N)))) := by
      change (((N + N) * (N + N)) + (((N + N) * (N + N)) + ((cost_stableOrder_tableBits N) +
        (cost_stableOrder_tableBits N)))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add
        (bound_stableOrder_tableBits N) (bound_stableOrder_tableBits N))))
    _ = _ := by
      unfold est_forms_traceBits
      ring

def cost_stableOrder_sensorBits (N : ℕ) : ℕ :=
  StableOrder.sensorBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N)

theorem bound_stableOrder_sensorBits (N : ℕ) :
    cost_stableOrder_sensorBits N ≤ valuev N := by
  calc
    _ ≤ (((N + N) * (N + N)) + (est_forms_traceBits N)) := by
      change (((N + N) * (N + N)) + (cost_forms_traceBits N)) ≤ _
      exact (Nat.add_le_add le_rfl (bound_forms_traceBits N))
    _ = _ := by
      unfold est_forms_traceBits valuev values
      ring

def cost_stableOrder_qBasisBits (N : ℕ) : ℕ :=
  StableOrder.qBasisBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_tableBits N)

def est_stableOrder_qBasisBits (N : ℕ) : ℕ :=
  4 * N ^ 2 + (valuev N)

theorem bound_stableOrder_qBasisBits (N : ℕ) :
    cost_stableOrder_qBasisBits N ≤ est_stableOrder_qBasisBits N := by
  calc
    _ ≤ (((N + N) * (N + N)) + (valuev N)) := by
      change (((N + N) * (N + N)) + (cost_stableOrder_sensorBits N)) ≤ _
      exact (Nat.add_le_add le_rfl (bound_stableOrder_sensorBits N))
    _ = _ := by
      unfold est_stableOrder_qBasisBits
      ring

def cost_pivot_inverseBits_3 (N : ℕ) : ℕ :=
  Pivot.inverseBits ((N + N) * (N + N)) ((cost_stableOrder_sensorBits N) + 0)

def est_pivot_inverseBits_3 (N : ℕ) : ℕ :=
  16 * N ^ 4 + 4 * (valuev N) * N ^ 2 + 8 * N ^ 2

theorem bound_pivot_inverseBits_3 (N : ℕ) :
    cost_pivot_inverseBits_3 N ≤ est_pivot_inverseBits_3 N := by
  calc
    _ ≤ (((N + N) * (N + N)) + (((N + N) * (N + N)) + ((((N + N) * (N + N)) + ((valuev N) + 0)) *
      ((N + N) * (N + N))))) := by
      change (((N + N) * (N + N)) + (((N + N) * (N + N)) + ((((N + N) * (N + N)) +
        ((cost_stableOrder_sensorBits N) + 0)) * ((N + N) * (N + N))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.add_le_add le_rfl
        (Nat.add_le_add (bound_stableOrder_sensorBits N) le_rfl)) le_rfl)))
    _ = _ := by
      unfold est_pivot_inverseBits_3
      ring

def cost_elimination_sizeBits_2 (N : ℕ) : ℕ :=
  Elimination.sizeBits ((N + N) * (N + N)) ((N + N) * (N + N)) 0 (cost_pivot_inverseBits_3 N)
    ((cost_stableOrder_sensorBits N) + 0)

def est_elimination_sizeBits_2 (N : ℕ) : ℕ :=
  16 * N ^ 4 + 4 * (valuev N) * N ^ 2 + 16 * N ^ 2 + (valuev N)

theorem bound_elimination_sizeBits_2 (N : ℕ) :
    cost_elimination_sizeBits_2 N ≤ est_elimination_sizeBits_2 N := by
  calc
    _ ≤ (((N + N) * (N + N)) + (((N + N) * (N + N)) + (((est_pivot_inverseBits_3 N) + ((valuev N) +
      0)) + 0))) := by
      change (((N + N) * (N + N)) + (((N + N) * (N + N)) + (((cost_pivot_inverseBits_3 N) +
        ((cost_stableOrder_sensorBits N) + 0)) + 0))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add
        (bound_pivot_inverseBits_3 N) (Nat.add_le_add (bound_stableOrder_sensorBits N) le_rfl))
        le_rfl)))
    _ = _ := by
      unfold est_pivot_inverseBits_3 est_elimination_sizeBits_2
      ring

def cost_elimination_costBits_2 (N : ℕ) : ℕ :=
  Elimination.costBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_sensorBits N) 0
    ((((N + N) * (N + N)) + ((cost_stableOrder_sensorBits N) + 0)) * ((N + N) * (N + N)))
    (cost_pivot_inverseBits_3 N)

def est_elimination_costBits_2 (N : ℕ) : ℕ :=
  32 * N ^ 4 + 8 * (valuev N) * N ^ 2 + 16 * N ^ 2 + (valuev N) + 1

theorem bound_elimination_costBits_2 (N : ℕ) :
    cost_elimination_costBits_2 N ≤ est_elimination_costBits_2 N := by
  calc
    _ ≤ (((((((N + N) * (N + N)) + ((valuev N) + 0)) * ((N + N) * (N + N))) + 0) +
      (est_elimination_sizeBits_2 N)) + 1) := by
      change (((((((N + N) * (N + N)) + ((cost_stableOrder_sensorBits N) + 0)) * ((N + N) * (N +
        N))) + 0) + (cost_elimination_sizeBits_2 N)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add le_rfl
        (Nat.add_le_add (bound_stableOrder_sensorBits N) le_rfl)) le_rfl) le_rfl)
        (bound_elimination_sizeBits_2 N)) le_rfl)
    _ = _ := by
      unfold est_elimination_sizeBits_2 est_elimination_costBits_2
      ring

def cost_elimination_smallBits_2 (N : ℕ) : ℕ :=
  Elimination.smallBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_sensorBits N) 0

def est_elimination_smallBits_2 (N : ℕ) : ℕ :=
  32 * N ^ 4 + 8 * (valuev N) * N ^ 2 + 16 * N ^ 2 + (valuev N) + 1

theorem bound_elimination_smallBits_2 (N : ℕ) :
    cost_elimination_smallBits_2 N ≤ est_elimination_smallBits_2 N := by
  exact bound_elimination_costBits_2 N

def cost_elimination_sizeBits_3 (N : ℕ) : ℕ :=
  Elimination.sizeBits ((N + N) * (N + N)) ((N + N) * (N + N)) 0 (cost_pivot_inverseBits_3 N)
    (cost_stableOrder_qBasisBits N)

def est_elimination_sizeBits_3 (N : ℕ) : ℕ :=
  16 * N ^ 4 + 4 * (valuev N) * N ^ 2 + 20 * N ^ 2 + (valuev N)

theorem bound_elimination_sizeBits_3 (N : ℕ) :
    cost_elimination_sizeBits_3 N ≤ est_elimination_sizeBits_3 N := by
  calc
    _ ≤ (((N + N) * (N + N)) + (((N + N) * (N + N)) + (((est_pivot_inverseBits_3 N) +
      (est_stableOrder_qBasisBits N)) + 0))) := by
      change (((N + N) * (N + N)) + (((N + N) * (N + N)) + (((cost_pivot_inverseBits_3 N) +
        (cost_stableOrder_qBasisBits N)) + 0))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add
        (bound_pivot_inverseBits_3 N) (bound_stableOrder_qBasisBits N)) le_rfl)))
    _ = _ := by
      unfold est_pivot_inverseBits_3 est_stableOrder_qBasisBits est_elimination_sizeBits_3
      ring

def cost_elimination_liftBits (N : ℕ) : ℕ :=
  Elimination.liftBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_sensorBits N) 0
    (cost_stableOrder_qBasisBits N)

def est_elimination_liftBits (N : ℕ) : ℕ :=
  48 * N ^ 4 + 12 * (valuev N) * N ^ 2 + 40 * N ^ 2 + 2 * (valuev N) + 2

theorem bound_elimination_liftBits (N : ℕ) :
    cost_elimination_liftBits N ≤ est_elimination_liftBits N := by
  calc
    _ ≤ (((((N + N) * (N + N)) + (est_elimination_smallBits_2 N)) + (est_elimination_sizeBits_3 N))
      + 1) := by
      change (((((N + N) * (N + N)) + (cost_elimination_smallBits_2 N)) +
        (cost_elimination_sizeBits_3 N)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_elimination_smallBits_2
        N)) (bound_elimination_sizeBits_3 N)) le_rfl)
    _ = _ := by
      unfold est_elimination_smallBits_2 est_elimination_sizeBits_3 est_elimination_liftBits
      ring

def cost_stableOrder_sectionBits (N : ℕ) : ℕ :=
  StableOrder.sectionBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_tableBits N)

theorem bound_stableOrder_sectionBits (N : ℕ) :
    cost_stableOrder_sectionBits N ≤ valuel N := by
  calc
    _ ≤ (est_elimination_liftBits N) := by
      change (cost_elimination_liftBits N) ≤ _
      exact (bound_elimination_liftBits N)
    _ = _ := by
      unfold est_elimination_liftBits valuel values
      ring

def cost_stableOrder_coverBits (N : ℕ) : ℕ :=
  StableOrder.coverBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N)

theorem bound_stableOrder_coverBits (N : ℕ) :
    cost_stableOrder_coverBits N ≤ valuem N := by
  calc
    _ ≤ (est_elimination_smallBits_2 N) := by
      change (cost_elimination_smallBits_2 N) ≤ _
      exact (bound_elimination_smallBits_2 N)
    _ = _ := by
      unfold est_elimination_smallBits_2 valuem values
      ring

def cost_corner_mulBits (N : ℕ) : ℕ :=
  Corner.mulBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N) (cost_stableOrder_sectionBits N)
    (cost_stableOrder_sectionBits N)

def est_corner_mulBits (N : ℕ) : ℕ :=
  8 * N ^ 2 + (valuea N) + 2 * (valuel N)

theorem bound_corner_mulBits (N : ℕ) :
    cost_corner_mulBits N ≤ est_corner_mulBits N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((valuel N) + (((N + N) * (N + N)) + ((valuel N) + (valuea N))))) :=
      by
      change (((N + N) * (N + N)) + ((cost_stableOrder_sectionBits N) + (((N + N) * (N + N)) +
        ((cost_stableOrder_sectionBits N) + (cost_stableOrder_tableBits N))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_stableOrder_sectionBits N) (Nat.add_le_add
        le_rfl (Nat.add_le_add (bound_stableOrder_sectionBits N) (bound_stableOrder_tableBits N)))))
    _ = _ := by
      unfold est_corner_mulBits
      ring

def cost_forms_gridBits_2 (N : ℕ) : ℕ :=
  Forms.gridBits ((N + N) * (N + N)) (cost_stableOrder_qBasisBits N)

def est_forms_gridBits_2 (N : ℕ) : ℕ :=
  8 * N ^ 2 + (valuev N) + 3

theorem bound_forms_gridBits_2 (N : ℕ) :
    cost_forms_gridBits_2 N ≤ est_forms_gridBits_2 N := by
  calc
    _ ≤ ((((1 + ((N + N) * (N + N))) + (est_stableOrder_qBasisBits N)) + 1) + 1) := by
      change ((((1 + ((N + N) * (N + N))) + (cost_stableOrder_qBasisBits N)) + 1) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound_stableOrder_qBasisBits N))
        le_rfl) le_rfl)
    _ = _ := by
      unfold est_stableOrder_qBasisBits est_forms_gridBits_2
      ring

def cost_stableOrder_coeffBits_3 (N : ℕ) : ℕ :=
  StableOrder.coeffBits ((N + N) * (N + N)) (cost_stableOrder_qBasisBits N)
    ((cost_stableOrder_sensorBits N) + (cost_corner_mulBits N))

def est_stableOrder_coeffBits_3 (N : ℕ) : ℕ :=
  32 * N ^ 4 + 4 * (valuev N) * N ^ 2 + 20 * N ^ 2 + (valuea N) + 2 * (valuel N) + (valuev N) + 1

theorem bound_stableOrder_coeffBits_3 (N : ℕ) :
    cost_stableOrder_coeffBits_3 N ≤ est_stableOrder_coeffBits_3 N := by
  calc
    _ ≤ ((1 + ((est_forms_gridBits_2 N) * ((N + N) * (N + N)))) + ((valuev N) + (est_corner_mulBits
      N))) := by
      change ((1 + ((cost_forms_gridBits_2 N) * ((N + N) * (N + N)))) +
        ((cost_stableOrder_sensorBits N) + (cost_corner_mulBits N))) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul (bound_forms_gridBits_2 N)
        le_rfl)) (Nat.add_le_add (bound_stableOrder_sensorBits N) (bound_corner_mulBits N)))
    _ = _ := by
      unfold est_forms_gridBits_2 est_corner_mulBits est_stableOrder_coeffBits_3
      ring

def cost_stableOrder_imageBits (N : ℕ) : ℕ :=
  StableOrder.imageBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_tableBits N)
    (cost_corner_mulBits N)

def est_stableOrder_imageBits (N : ℕ) : ℕ :=
  32 * N ^ 4 + 4 * (valuev N) * N ^ 2 + 20 * N ^ 2 + (valuea N) + 2 * (valuel N) + (valuev N) + 1

theorem bound_stableOrder_imageBits (N : ℕ) :
    cost_stableOrder_imageBits N ≤ est_stableOrder_imageBits N := by
  exact bound_stableOrder_coeffBits_3 N

def cost_stableOrder_qTableBits (N : ℕ) : ℕ :=
  StableOrder.qTableBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_tableBits N)

theorem bound_stableOrder_qTableBits (N : ℕ) :
    cost_stableOrder_qTableBits N ≤ valuec N := by
  calc
    _ ≤ (est_stableOrder_imageBits N) := by
      change (cost_stableOrder_imageBits N) ≤ _
      exact (bound_stableOrder_imageBits N)
    _ = _ := by
      unfold est_stableOrder_imageBits valuec values
      ring

def cost_stableOrder_coeffBits_4 (N : ℕ) : ℕ :=
  StableOrder.coeffBits ((N + N) * (N + N)) (cost_stableOrder_qBasisBits N)
    ((cost_stableOrder_sensorBits N) + (cost_stableOrder_idBits N))

def est_stableOrder_coeffBits_4 (N : ℕ) : ℕ :=
  32 * N ^ 4 + 4 * (valuev N) * N ^ 2 + 12 * N ^ 2 + (valueb N) + (valuev N) + 1

theorem bound_stableOrder_coeffBits_4 (N : ℕ) :
    cost_stableOrder_coeffBits_4 N ≤ est_stableOrder_coeffBits_4 N := by
  calc
    _ ≤ ((1 + ((est_forms_gridBits_2 N) * ((N + N) * (N + N)))) + ((valuev N) + (valueb N))) := by
      change ((1 + ((cost_forms_gridBits_2 N) * ((N + N) * (N + N)))) +
        ((cost_stableOrder_sensorBits N) + (cost_stableOrder_idBits N))) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul (bound_forms_gridBits_2 N)
        le_rfl)) (Nat.add_le_add (bound_stableOrder_sensorBits N) (bound_stableOrder_idBits N)))
    _ = _ := by
      unfold est_forms_gridBits_2 est_stableOrder_coeffBits_4
      ring

def cost_stableOrder_imageBits_2 (N : ℕ) : ℕ :=
  StableOrder.imageBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_tableBits N)
    (cost_stableOrder_idBits N)

theorem bound_stableOrder_imageBits_2 (N : ℕ) :
    cost_stableOrder_imageBits_2 N ≤ valued N := by
  calc
    _ ≤ (est_stableOrder_coeffBits_4 N) := by
      change (cost_stableOrder_coeffBits_4 N) ≤ _
      exact (bound_stableOrder_coeffBits_4 N)
    _ = _ := by
      unfold est_stableOrder_coeffBits_4 valued values
      ring

end WilliamsSSE.Paper.ShortLag.Numerics
