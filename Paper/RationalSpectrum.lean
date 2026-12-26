import Paper.SignedLag
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Nonzero spectral multiplicities for isomorphic stationary modules
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix Module
open WilliamsSSE.Signed (Mat)
open scoped TensorProduct
variable {m n k : ℕ} {A : Mat m m} {B : Mat n n}

open Williams.StationaryTriangles Polynomial
open WilliamsSSE.Signed (Chain)
variable {K : Type} [Field K] {z : K}

theorem away_zero (hz : z ≠ 0) (d : ℕ) (T : Matrix (Fin m) (Fin m) K) :
    rootMultiplicity z (X ^ d * T.charpoly) = rootMultiplicity z T.charpoly := by
  have h : ¬ (X ^ d : K[X]).IsRoot z := by simp [IsRoot,pow_ne_zero d hz]
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero d X_ne_zero)
    (Matrix.charpoly_monic T).ne_zero),rootMultiplicity_eq_zero h,zero_add]

theorem spectrum_step (hz : z ≠ 0) (P : Matrix (Fin m) (Fin n) K)
    (Q : Matrix (Fin n) (Fin m) K) :
    rootMultiplicity z (P * Q).charpoly = rootMultiplicity z (Q * P).charpoly := by
  have h := congrArg (rootMultiplicity z) (Matrix.charpoly_mul_comm' P Q)
  rw [away_zero hz,away_zero hz] at h
  exact h

theorem spectrum_chain (hz : z ≠ 0) {H : Type} [AddCommGroup H] {s : MatrixRule H}
    {M : ZMat m m} {N : ZMat n n} {U : ZMat m n} {v : H} (w : Chain s M N U v) :
    rootMultiplicity z (M.map (Int.castRingHom K)).charpoly =
      rootMultiplicity z (N.map (Int.castRingHom K)).charpoly := by
  induction w with
  | nil => rfl
  | cons P Q _ ih =>
    refine Eq.trans ?_ ih
    rw [Matrix.map_mul,Matrix.map_mul]
    exact spectrum_step hz _ _

theorem StationaryIso.multiplicity {e : D B ≃ₗ[ℤ] D A} (h : StationaryIso e)
    (hz : z ≠ 0) :
    rootMultiplicity z (A.map (Nat.castRingHom K)).charpoly =
      rootMultiplicity z (B.map (Nat.castRingHom K)).charpoly := by
  obtain ⟨_,_,_,_,w⟩ := h.word (SG.rule 1)
  have ht := spectrum_chain hz w
  have castA : (ints A).map (Int.castRingHom K) = A.map (Nat.castRingHom K) := by
    ext; simp
  have castB : (ints B).map (Int.castRingHom K) = B.map (Nat.castRingHom K) := by
    ext; simp
  rw [castA,castB] at ht
  exact ht

end WilliamsSSE.Paper.Stationary
end
