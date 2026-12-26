import Paper.LagDisplayGraph
import Mathlib.Tactic.Ring

/-! # Arithmetic for the integral and nilpotent corrections -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

def cost_pivot_inverseBits_4 (N : ℕ) : ℕ :=
  Pivot.inverseBits ((((N + N) * (N + N)) + 1) * (((N + N) * (N + N)) * ((N + N) * (N + N))))
    ((cost_corner_allowance N) + 1)

def est_pivot_inverseBits_4 (N : ℕ) : ℕ :=
  4096 * N ^ 12 + 2048 * N ^ 10 + 256 * N ^ 8 + 64 * (valueZ N) * N ^ 6 + 192 * N ^ 6 + 16 * (valueZ
    N) * N ^ 4 + 48 * N ^ 4

theorem bound_pivot_inverseBits_4 (N : ℕ) :
    cost_pivot_inverseBits_4 N ≤ est_pivot_inverseBits_4 N := by
  calc
    _ ≤ (((((N + N) * (N + N)) + 1) * (((N + N) * (N + N)) * ((N + N) * (N + N)))) + (((((N + N) *
      (N + N)) + 1) * (((N + N) * (N + N)) * ((N + N) * (N + N)))) + ((((((N + N) * (N + N)) + 1) *
      (((N + N) * (N + N)) * ((N + N) * (N + N)))) + ((valueZ N) + 1)) * ((((N + N) * (N + N)) + 1)
      * (((N + N) * (N + N)) * ((N + N) * (N + N))))))) := by
      change (((((N + N) * (N + N)) + 1) * (((N + N) * (N + N)) * ((N + N) * (N + N)))) + (((((N +
        N) * (N + N)) + 1) * (((N + N) * (N + N)) * ((N + N) * (N + N)))) + ((((((N + N) * (N + N))
        + 1) * (((N + N) * (N + N)) * ((N + N) * (N + N)))) + ((cost_corner_allowance N) + 1)) *
        ((((N + N) * (N + N)) + 1) * (((N + N) * (N + N)) * ((N + N) * (N + N))))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.add_le_add le_rfl
        (Nat.add_le_add (bound_corner_allowance N) le_rfl)) le_rfl)))
    _ = _ := by
      unfold est_pivot_inverseBits_4
      ring

def cost_frames_kernelBits (N : ℕ) : ℕ :=
  Frames.kernelBits ((((N + N) * (N + N)) + 1) * (((N + N) * (N + N)) * ((N + N) * (N + N))))
    ((cost_corner_allowance N) + 1)

theorem bound_frames_kernelBits (N : ℕ) :
    cost_frames_kernelBits N ≤ valueD N := by
  calc
    _ ≤ ((((((N + N) * (N + N)) + 1) * (((N + N) * (N + N)) * ((N + N) * (N + N)))) +
      ((est_pivot_inverseBits_4 N) + ((valueZ N) + 1))) + 1) := by
      change ((((((N + N) * (N + N)) + 1) * (((N + N) * (N + N)) * ((N + N) * (N + N)))) +
        ((cost_pivot_inverseBits_4 N) + ((cost_corner_allowance N) + 1))) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add (bound_pivot_inverseBits_4 N)
        (Nat.add_le_add (bound_corner_allowance N) le_rfl))) le_rfl)
    _ = _ := by
      unfold est_pivot_inverseBits_4 valueD values
      ring

def cost_frames_choiceBits (N : ℕ) : ℕ :=
  Frames.choiceBits ((((N + N) * (N + N)) + 1) * (((N + N) * (N + N)) * ((N + N) * (N + N)))) (((N +
    N) * (N + N)) * ((N + N) * (N + N))) ((N + N) * (N + N)) ((cost_corner_allowance N) + 1)

def est_frames_choiceBits (N : ℕ) : ℕ :=
  16 * N ^ 4 + 4 * N ^ 2 + (valueD N)

theorem bound_frames_choiceBits (N : ℕ) :
    cost_frames_choiceBits N ≤ est_frames_choiceBits N := by
  calc
    _ ≤ ((((N + N) * (N + N)) * ((N + N) * (N + N))) + ((valueD N) + ((N + N) * (N + N)))) := by
      change ((((N + N) * (N + N)) * ((N + N) * (N + N))) + ((cost_frames_kernelBits N) + ((N + N) *
        (N + N)))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_frames_kernelBits N) le_rfl))
    _ = _ := by
      unfold est_frames_choiceBits
      ring

def cost_frames_matrixBits (N : ℕ) : ℕ :=
  Frames.matrixBits (((N + N) * (N + N)) + 1) ((N + N) * (N + N)) (cost_corner_allowance N)

def est_frames_matrixBits (N : ℕ) : ℕ :=
  16 * N ^ 4 + 4 * N ^ 2 + (valueD N)

theorem bound_frames_matrixBits (N : ℕ) :
    cost_frames_matrixBits N ≤ est_frames_matrixBits N := by
  exact bound_frames_choiceBits N

def cost_frames_denominatorBits (N : ℕ) : ℕ :=
  Frames.denominatorBits (((N + N) * (N + N)) + 1) ((N + N) * (N + N)) (cost_corner_allowance N)

def est_frames_denominatorBits (N : ℕ) : ℕ :=
  64 * N ^ 6 + 32 * N ^ 4 + 4 * (valueD N) * N ^ 2

theorem bound_frames_denominatorBits (N : ℕ) :
    cost_frames_denominatorBits N ≤ est_frames_denominatorBits N := by
  calc
    _ ≤ ((((N + N) * (N + N)) + (est_frames_matrixBits N)) * ((N + N) * (N + N))) := by
      change ((((N + N) * (N + N)) + (cost_frames_matrixBits N)) * ((N + N) * (N + N))) ≤ _
      exact (Nat.mul_le_mul (Nat.add_le_add le_rfl (bound_frames_matrixBits N)) le_rfl)
    _ = _ := by
      unfold est_frames_matrixBits est_frames_denominatorBits
      ring

def cost_frames_budget (N : ℕ) : ℕ :=
  Frames.budget (((N + N) * (N + N)) + 1) ((N + N) * (N + N)) (cost_corner_allowance N)

theorem bound_frames_budget (N : ℕ) :
    cost_frames_budget N ≤ valuef N := by
  calc
    _ ≤ ((est_frames_matrixBits N) + (est_frames_denominatorBits N)) := by
      change ((cost_frames_matrixBits N) + (cost_frames_denominatorBits N)) ≤ _
      exact (Nat.add_le_add (bound_frames_matrixBits N) (bound_frames_denominatorBits N))
    _ = _ := by
      unfold est_frames_matrixBits est_frames_denominatorBits valuef values
      ring

def cost_frames_localBits (N : ℕ) : ℕ :=
  Frames.localBits (((N + N) * (N + N)) + 1) ((N + N) * (N + N)) (cost_corner_allowance N)

def est_frames_localBits (N : ℕ) : ℕ :=
  8 * N ^ 2 + (valueZ N) + 2 * (valuef N)

theorem bound_frames_localBits (N : ℕ) :
    cost_frames_localBits N ≤ est_frames_localBits N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((((N + N) * (N + N)) + ((valuef N) + (valueZ N))) + (valuef N))) :=
      by
      change (((N + N) * (N + N)) + ((((N + N) * (N + N)) + ((cost_frames_budget N) +
        (cost_corner_allowance N))) + (cost_frames_budget N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
        (bound_frames_budget N) (bound_corner_allowance N))) (bound_frames_budget N)))
    _ = _ := by
      unfold est_frames_localBits
      ring

def cost_frames_endBits (N : ℕ) : ℕ :=
  Frames.endBits (((N + N) * (N + N)) + 1) ((N + N) * (N + N)) (cost_corner_allowance N) N

def est_frames_endBits (N : ℕ) : ℕ :=
  12 * N ^ 3 + (valueZ N) * N + 2 * (valuef N) * N + 4 * N ^ 2 + (valuef N)

theorem bound_frames_endBits (N : ℕ) :
    cost_frames_endBits N ≤ est_frames_endBits N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((valuef N) + ((((N + N) * (N + N)) + (est_frames_localBits N)) *
      N))) := by
      change (((N + N) * (N + N)) + ((cost_frames_budget N) + ((((N + N) * (N + N)) +
        (cost_frames_localBits N)) * N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_frames_budget N) (Nat.mul_le_mul
        (Nat.add_le_add le_rfl (bound_frames_localBits N)) le_rfl)))
    _ = _ := by
      unfold est_frames_localBits est_frames_endBits
      ring

def cost_frames_correctedBits (N : ℕ) : ℕ :=
  Frames.correctedBits ((N + N) * (N + N)) (cost_frames_localBits N) N

def est_frames_correctedBits (N : ℕ) : ℕ :=
  24 * N ^ 3 + 2 * (valueZ N) * N + 4 * (valuef N) * N + 16 * N ^ 2 + (valueZ N) + 2 * (valuef N)

theorem bound_frames_correctedBits (N : ℕ) :
    cost_frames_correctedBits N ≤ est_frames_correctedBits N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((((N + N) * (N + N)) + (((((N + N) * (N + N)) +
      (est_frames_localBits N)) * N) + (est_frames_localBits N))) + ((((N + N) * (N + N)) +
      (est_frames_localBits N)) * N))) := by
      change (((N + N) * (N + N)) + ((((N + N) * (N + N)) + (((((N + N) * (N + N)) +
        (cost_frames_localBits N)) * N) + (cost_frames_localBits N))) + ((((N + N) * (N + N)) +
        (cost_frames_localBits N)) * N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.mul_le_mul (Nat.add_le_add le_rfl (bound_frames_localBits N)) le_rfl)
        (bound_frames_localBits N))) (Nat.mul_le_mul (Nat.add_le_add le_rfl (bound_frames_localBits
        N)) le_rfl)))
    _ = _ := by
      unfold est_frames_localBits est_frames_correctedBits
      ring

def cost_frames_cycleBits (N : ℕ) : ℕ :=
  Frames.cycleBits (((N + N) * (N + N)) + 1) ((N + N) * (N + N)) (cost_corner_allowance N) N

def est_frames_cycleBits (N : ℕ) : ℕ :=
  24 * N ^ 3 + 2 * (valueZ N) * N + 4 * (valuef N) * N + 16 * N ^ 2 + (valueZ N) + 2 * (valuef N)

theorem bound_frames_cycleBits (N : ℕ) :
    cost_frames_cycleBits N ≤ est_frames_cycleBits N := by
  exact bound_frames_correctedBits N

def cost_corner_price (N : ℕ) : ℕ :=
  Corner.price ((N + N) * (N + N)) (cost_corner_roomBits N) (cost_corner_roomBits N)
    (cost_frames_endBits N)

def est_corner_price (N : ℕ) : ℕ :=
  64 * N ^ 4 + 8 * (valuec N) * N ^ 2 + 8 * (valued N) * N ^ 2 + 12 * N ^ 3 + (valueZ N) * N + 2 *
    (valuef N) * N + 84 * N ^ 2 + 6 * (valuec N) + 6 * (valued N) + (valuef N) + 19

theorem bound_corner_price (N : ℕ) :
    cost_corner_price N ≤ est_corner_price N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((((N + N) * (N + N)) + ((est_forms_capBits N) + (est_frames_endBits
      N))) + (est_corner_roomBits N))) := by
      change (((N + N) * (N + N)) + ((((N + N) * (N + N)) + ((cost_forms_capBits N) +
        (cost_frames_endBits N))) + (cost_corner_roomBits N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
        (bound_forms_capBits N) (bound_frames_endBits N))) (bound_corner_roomBits N)))
    _ = _ := by
      unfold est_forms_capBits est_frames_endBits est_corner_roomBits est_corner_price
      ring

def cost_corner_price_2 (N : ℕ) : ℕ :=
  Corner.price ((N + N) * (N + N)) (cost_corner_roomBits N) (cost_corner_roomBits N)
    (cost_frames_cycleBits N)

def est_corner_price_2 (N : ℕ) : ℕ :=
  64 * N ^ 4 + 8 * (valuec N) * N ^ 2 + 8 * (valued N) * N ^ 2 + 24 * N ^ 3 + 2 * (valueZ N) * N + 4
    * (valuef N) * N + 96 * N ^ 2 + (valueZ N) + 6 * (valuec N) + 6 * (valued N) + 2 * (valuef N) +
    19

theorem bound_corner_price_2 (N : ℕ) :
    cost_corner_price_2 N ≤ est_corner_price_2 N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((((N + N) * (N + N)) + ((est_forms_capBits N) +
      (est_frames_cycleBits N))) + (est_corner_roomBits N))) := by
      change (((N + N) * (N + N)) + ((((N + N) * (N + N)) + ((cost_forms_capBits N) +
        (cost_frames_cycleBits N))) + (cost_corner_roomBits N))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
        (bound_forms_capBits N) (bound_frames_cycleBits N))) (bound_corner_roomBits N)))
    _ = _ := by
      unfold est_forms_capBits est_frames_cycleBits est_corner_roomBits est_corner_price_2
      ring

def cost_corner_frameBits (N : ℕ) : ℕ :=
  Corner.frameBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_corner_allowance N) N
    (cost_corner_roomBits N)

theorem bound_corner_frameBits (N : ℕ) :
    cost_corner_frameBits N ≤ valueh N := by
  calc
    _ ≤ ((((est_frames_endBits N) + (est_corner_price N)) + (est_frames_cycleBits N)) +
      (est_corner_price_2 N)) := by
      change ((((cost_frames_endBits N) + (cost_corner_price N)) + (cost_frames_cycleBits N)) +
        (cost_corner_price_2 N)) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound_frames_endBits N)
        (bound_corner_price N)) (bound_frames_cycleBits N)) (bound_corner_price_2 N))
    _ = _ := by
      unfold est_frames_endBits est_corner_price est_frames_cycleBits est_corner_price_2 valueh
        values
      ring

def cost_corner_mulBits_2 (N : ℕ) : ℕ :=
  Corner.mulBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N) (cost_stableOrder_idBits N) (((N
    + N) * (N + N)) + ((cost_corner_frameBits N) + (cost_stableOrder_sectionBits N)))

def est_corner_mulBits_2 (N : ℕ) : ℕ :=
  12 * N ^ 2 + (valuea N) + (valueb N) + (valueh N) + (valuel N)

theorem bound_corner_mulBits_2 (N : ℕ) :
    cost_corner_mulBits_2 N ≤ est_corner_mulBits_2 N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((((N + N) * (N + N)) + ((valueh N) + (valuel N))) + (((N + N) * (N +
      N)) + ((valueb N) + (valuea N))))) := by
      change (((N + N) * (N + N)) + ((((N + N) * (N + N)) + ((cost_corner_frameBits N) +
        (cost_stableOrder_sectionBits N))) + (((N + N) * (N + N)) + ((cost_stableOrder_idBits N) +
        (cost_stableOrder_tableBits N))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
        (bound_corner_frameBits N) (bound_stableOrder_sectionBits N))) (Nat.add_le_add le_rfl
        (Nat.add_le_add (bound_stableOrder_idBits N) (bound_stableOrder_tableBits N)))))
    _ = _ := by
      unfold est_corner_mulBits_2
      ring

def cost_corner_mulBits_3 (N : ℕ) : ℕ :=
  Corner.mulBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N) (cost_corner_mulBits_2 N)
    (cost_stableOrder_idBits N)

def est_corner_mulBits_3 (N : ℕ) : ℕ :=
  20 * N ^ 2 + 2 * (valuea N) + 2 * (valueb N) + (valueh N) + (valuel N)

theorem bound_corner_mulBits_3 (N : ℕ) :
    cost_corner_mulBits_3 N ≤ est_corner_mulBits_3 N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((valueb N) + (((N + N) * (N + N)) + ((est_corner_mulBits_2 N) +
      (valuea N))))) := by
      change (((N + N) * (N + N)) + ((cost_stableOrder_idBits N) + (((N + N) * (N + N)) +
        ((cost_corner_mulBits_2 N) + (cost_stableOrder_tableBits N))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_stableOrder_idBits N) (Nat.add_le_add
        le_rfl (Nat.add_le_add (bound_corner_mulBits_2 N) (bound_stableOrder_tableBits N)))))
    _ = _ := by
      unfold est_corner_mulBits_2 est_corner_mulBits_3
      ring

def cost_corner_projectBits (N : ℕ) : ℕ :=
  Corner.projectBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_tableBits N)
    (cost_stableOrder_idBits N) (cost_stableOrder_sectionBits N) (cost_corner_frameBits N)

def est_corner_projectBits (N : ℕ) : ℕ :=
  20 * N ^ 2 + 2 * (valuea N) + 2 * (valueb N) + (valueh N) + (valuel N)

theorem bound_corner_projectBits (N : ℕ) :
    cost_corner_projectBits N ≤ est_corner_projectBits N := by
  exact bound_corner_mulBits_3 N

def cost_corner_mulBits_4 (N : ℕ) : ℕ :=
  Corner.mulBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N) (cost_corner_projectBits N)
    (cost_corner_projectBits N)

def est_corner_mulBits_4 (N : ℕ) : ℕ :=
  48 * N ^ 2 + 5 * (valuea N) + 4 * (valueb N) + 2 * (valueh N) + 2 * (valuel N)

theorem bound_corner_mulBits_4 (N : ℕ) :
    cost_corner_mulBits_4 N ≤ est_corner_mulBits_4 N := by
  calc
    _ ≤ (((N + N) * (N + N)) + ((est_corner_projectBits N) + (((N + N) * (N + N)) +
      ((est_corner_projectBits N) + (valuea N))))) := by
      change (((N + N) * (N + N)) + ((cost_corner_projectBits N) + (((N + N) * (N + N)) +
        ((cost_corner_projectBits N) + (cost_stableOrder_tableBits N))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add (bound_corner_projectBits N) (Nat.add_le_add
        le_rfl (Nat.add_le_add (bound_corner_projectBits N) (bound_stableOrder_tableBits N)))))
    _ = _ := by
      unfold est_corner_projectBits est_corner_mulBits_4
      ring

def cost_corner_mulBits_5 (N : ℕ) : ℕ :=
  Corner.mulBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N) (((cost_corner_mulBits_4 N) +
    (cost_stableOrder_idBits N)) + 1) 0

def est_corner_mulBits_5 (N : ℕ) : ℕ :=
  56 * N ^ 2 + 6 * (valuea N) + 5 * (valueb N) + 2 * (valueh N) + 2 * (valuel N) + 1

theorem bound_corner_mulBits_5 (N : ℕ) :
    cost_corner_mulBits_5 N ≤ est_corner_mulBits_5 N := by
  calc
    _ ≤ (((N + N) * (N + N)) + (0 + (((N + N) * (N + N)) + ((((est_corner_mulBits_4 N) + (valueb N))
      + 1) + (valuea N))))) := by
      change (((N + N) * (N + N)) + (0 + (((N + N) * (N + N)) + ((((cost_corner_mulBits_4 N) +
        (cost_stableOrder_idBits N)) + 1) + (cost_stableOrder_tableBits N))))) ≤ _
      exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (bound_corner_mulBits_4 N) (bound_stableOrder_idBits N))
        le_rfl) (bound_stableOrder_tableBits N)))))
    _ = _ := by
      unfold est_corner_mulBits_4 est_corner_mulBits_5
      ring

def cost_corner_layerBits (N : ℕ) : ℕ :=
  Corner.layerBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N) (cost_stableOrder_idBits N)
    (cost_corner_projectBits N)

def est_corner_layerBits (N : ℕ) : ℕ :=
  76 * N ^ 2 + 8 * (valuea N) + 7 * (valueb N) + 3 * (valueh N) + 3 * (valuel N) + 2

theorem bound_corner_layerBits (N : ℕ) :
    cost_corner_layerBits N ≤ est_corner_layerBits N := by
  calc
    _ ≤ (((est_corner_projectBits N) + (est_corner_mulBits_5 N)) + 1) := by
      change (((cost_corner_projectBits N) + (cost_corner_mulBits_5 N)) + 1) ≤ _
      exact (Nat.add_le_add (Nat.add_le_add (bound_corner_projectBits N) (bound_corner_mulBits_5 N))
        le_rfl)
    _ = _ := by
      unfold est_corner_projectBits est_corner_mulBits_5 est_corner_layerBits
      ring

def cost_corner_seriesBits (N : ℕ) : ℕ :=
  Corner.seriesBits ((N + N) * (N + N)) (cost_stableOrder_tableBits N) (cost_stableOrder_idBits N)
    (cost_corner_projectBits N) ((((N + N) * (N + N)) + 1) - 1)

def est_corner_seriesBits (N : ℕ) : ℕ :=
  304 * N ^ 4 + 32 * (valuea N) * N ^ 2 + 28 * (valueb N) * N ^ 2 + 12 * (valueh N) * N ^ 2 + 12 *
    (valuel N) * N ^ 2 + 104 * N ^ 2 + 10 * (valuea N) + 9 * (valueb N) + 4 * (valueh N) + 4 *
    (valuel N) + 2

theorem bound_corner_seriesBits (N : ℕ) :
    cost_corner_seriesBits N ≤ est_corner_seriesBits N := by
  calc
    _ ≤ ((est_corner_projectBits N) + ((((N + N) * (N + N)) + 1) * (est_corner_layerBits N))) := by
      change ((cost_corner_projectBits N) + (((((N + N) * (N + N)) + 1) - 1) *
        (cost_corner_layerBits N))) ≤ _
      exact (Nat.add_le_add (bound_corner_projectBits N) (Nat.mul_le_mul (Nat.sub_le _ _)
        (bound_corner_layerBits N)))
    _ = _ := by
      unfold est_corner_projectBits est_corner_layerBits est_corner_seriesBits
      ring

def cost_corner_liftBits (N : ℕ) : ℕ :=
  Corner.liftBits ((N + N) * (N + N)) ((N + N) * (N + N)) (cost_stableOrder_tableBits N)
    (cost_stableOrder_idBits N) (cost_stableOrder_sectionBits N) (cost_corner_frameBits N) (((N + N)
    * (N + N)) + 1)

theorem bound_corner_liftBits (N : ℕ) :
    cost_corner_liftBits N ≤ valueq N := by
  calc
    _ ≤ (est_corner_seriesBits N) := by
      change (cost_corner_seriesBits N) ≤ _
      exact (bound_corner_seriesBits N)
    _ = _ := by
      unfold est_corner_seriesBits valueq values
      ring

end WilliamsSSE.Paper.ShortLag.Numerics
