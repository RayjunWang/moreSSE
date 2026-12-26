import Paper.Parameters
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The two signed moves of the enrollment walk

A false sign denotes the plus row of the table. The perturbation is
maintained in ℤ. The factor swap will be converted to ℕ only after
positivity has been proved.
-/
set_option autoImplicit false

namespace SSEID.Enrollment

open Matrix
open scoped Matrix

abbrev Vector (d : ℕ) := Fin d → ℤ
abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℤ
abbrev NSquare (d : ℕ) := Matrix (Fin d) (Fin d) ℕ

structure Move (d : ℕ) where
  neg : Bool
  i : Fin d
  j : Fin d
  deriving DecidableEq

structure State (d : ℕ) where
  u : Vector d
  v : Vector d
  noise : Square d

variable {d : ℕ}

def Move.flip (e : Move d) : Move d := ⟨!e.neg,e.i,e.j⟩

def Move.sign (e : Move d) : ℤ := if e.neg then 1 else -1
def Move.left (e : Move d) : Square d := transvection e.i e.j e.sign
def Move.right (e : Move d) : Square d := transvection e.i e.j (-e.sign)
def Move.small (e : Move d) : Square d := transvection e.i e.j 1

def State.eligible (s : State d) (e : Move d) : Prop :=
  e.i ≠ e.j ∧ (if e.neg then s.v e.i < s.v e.j else s.u e.j < s.u e.i)

instance (s : State d) (e : Move d) : Decidable (s.eligible e) := by
  unfold State.eligible
  infer_instance

def State.mat (s : State d) (M : ℕ) : Square d :=
  (M : ℤ) • vecMulVec s.u s.v + s.noise

def State.left (s : State d) (e : Move d) : State d :=
  ⟨e.left *ᵥ s.u, s.v, e.left * s.noise⟩

def State.right (s : State d) (e : Move d) : State d :=
  ⟨s.u, s.v ᵥ* e.right, s.noise * e.right⟩

def State.update (s : State d) (e : Move d) : State d := (s.left e).right e

def State.R (s : State d) (e : Move d) (M : ℕ) :=
  if e.neg then (s.right e).mat M else e.small

def State.S (s : State d) (e : Move d) (M : ℕ) :=
  if e.neg then e.small else (s.left e).mat M

theorem Move.left_right (e : Move d) (h : e.i ≠ e.j) : e.left * e.right = 1 := by
  rw [left, right, transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero]

theorem Move.right_left (e : Move d) (h : e.i ≠ e.j) : e.right * e.left = 1 := by
  rw [left, right, transvection_mul_transvection_same _ _ h, neg_add_cancel, transvection_zero]

theorem State.dot_update (s : State d) (e : Move d) (h : s.eligible e) :
    (s.update e).v ⬝ᵥ (s.update e).u = s.v ⬝ᵥ s.u := by
  change (s.v ᵥ* e.right) ⬝ᵥ (e.left *ᵥ s.u) = _
  rw [dotProduct_mulVec, vecMul_vecMul, e.right_left h.1, vecMul_one]

theorem State.mat_left (s : State d) (e : Move d) (M : ℕ) :
    (s.left e).mat M = e.left * s.mat M := by
  simp only [mat, left, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec]

theorem State.mat_right (s : State d) (e : Move d) (M : ℕ) :
    (s.right e).mat M = s.mat M * e.right := by
  simp only [mat, right, Matrix.add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul]

theorem State.mat_update (s : State d) (e : Move d) (M : ℕ) :
    (s.update e).mat M = e.left * s.mat M * e.right := by
  rw [update, mat_right, mat_left]

theorem State.swap (s : State d) (e : Move d) (M : ℕ) (h : s.eligible e) :
    s.R e M * s.S e M = s.mat M ∧ s.S e M * s.R e M = (s.update e).mat M := by
  unfold R S
  rw [mat_update]
  by_cases ht : e.neg = true
  · have hs : e.small = e.left := by simp only [Move.small, Move.left, Move.sign, ht, ↓reduceIte]
    rw [if_pos ht, if_pos ht, hs, mat_right, Matrix.mul_assoc, e.right_left h.1,
      Matrix.mul_one, Matrix.mul_assoc]
    exact ⟨rfl,rfl⟩
  · have hs : e.small = e.right := by
      rw [Move.small, Move.right, Move.sign, if_neg ht, neg_neg]
    rw [if_neg ht, if_neg ht, hs, mat_left, ← Matrix.mul_assoc, e.right_left h.1, Matrix.one_mul]
    exact ⟨rfl,rfl⟩

theorem Move.left_apply (e : Move d) (u : Vector d) (i : Fin d) :
    (e.left *ᵥ u) i = u i + if i = e.i then e.sign * u e.j else 0 := by
  rw [left, transvection, add_mulVec, one_mulVec, single_mulVec, Pi.add_apply]
  by_cases hi : i = e.i
  · simp only [hi, Function.update_self, ↓reduceIte]
  · simp only [Function.update_of_ne hi, Pi.zero_apply, hi, ↓reduceIte]

theorem Move.right_apply (e : Move d) (v : Vector d) (j : Fin d) :
    (v ᵥ* e.right) j = v j + if j = e.j then -e.sign * v e.i else 0 := by
  rw [← mulVec_transpose, right, transvection, transpose_add, transpose_one,
    transpose_single, add_mulVec, one_mulVec, single_mulVec, Pi.add_apply]
  by_cases hj : j = e.j
  · simp only [hj, Function.update_self, ↓reduceIte]
  · simp only [Function.update_of_ne hj, Pi.zero_apply, hj, ↓reduceIte]

theorem Move.small_range (e : Move d) (h : e.i ≠ e.j) (i j : Fin d) :
    e.small i j = 0 ∨ e.small i j = 1 := by
  simp only [small, transvection, Matrix.add_apply, one_apply, single_apply]
  split <;> split <;> simp_all

end SSEID.Enrollment
