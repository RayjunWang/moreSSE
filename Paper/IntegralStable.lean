import Paper.IntegralClear

/-! # Stable lifts of arbitrary determinant-one polynomial matrices -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegralReduction
open Matrix Williams Williams.Depth

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B : Matrix I I ℤ} {S : Finset I} {a i j : I}

open Polynomial Williams.StationaryTriangles

theorem constant (h : Depth.Word 1 A) :
    Depth.Word 1 ((C : ℤ →+* Polynomial ℤ).mapMatrix A) := by
  induction h with
  | empty =>
    rw [map_one]
    exact Depth.Word.empty
  | step i j ij t =>
    have k : (C : ℤ →+* Polynomial ℤ).mapMatrix (Matrix.single i j (1*t)) =
        Matrix.single i j (1*C t) := by
      ext r s
      simp [RingHom.mapMatrix_apply, Matrix.single_apply, apply_ite C]
    rw [map_add, map_one, k]
    exact Depth.Word.step i j ij _
  | join _ _ g h =>
    rw [map_mul]
    exact Depth.Word.join g h

/-- This includes the integer change of basis before polynomial degree
reduction. No hypothesis about the constant term of the matrix is needed. -/
theorem polynomial (H : Matrix I I (Polynomial ℤ)) (d : H.det = 1) :
    Elementary.StableWord H := by
  let L := Elementary.aug.mapMatrix H
  have f : L.det = 1 := by
    unfold L
    rw [← RingHom.map_det, d, map_one]
  refine Elementary.transfer (Elementary.of_word (constant (integer f))) ?_ d ?_
  · rw [← RingHom.map_det, f, map_one]
  · ext i j
    change constantCoeff (C (L i j)) = L i j
    change (C (L i j)).coeff 0 = L i j
    rw [coeff_C_zero]

end WilliamsSSE.Paper.IntegralReduction
