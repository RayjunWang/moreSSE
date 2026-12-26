import Paper.ScanRow
import Mathlib.Algebra.Polynomial.Inductions

/-! # Arbitrary integer symbols with second argument t as a pivot sum -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Scan
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Paper.Residues
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r l : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}
variable {F : Board l N} {U : RingAt N}
variable {i j u : Fin (n+1)} {w : ℕ → ℤ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}

theorem evaluated (h : 0 < N) (w : ℕ → ℤ) (n : ℕ) :
    total h (companion n w) 1 = digit h (roll N w n) (tau N) := by
  rw [total,sum_eq_single (Fin.last n)]
  · change score h (scan N (companion n w) (Fin.last n)) = _
    rw [single_score,final_row h,neg_neg,Fin.val_last]
  · intro j _ g
    have ne : j.val ≠ n := fun e => g (Fin.ext e)
    change score h (scan N (companion n w) j) = _
    rw [single_score,early h (by omega) le_rfl,neg_zero,digit_zero]
  simp

theorem roll_eq {z : ℕ → ℤ} (g : ∀ k ≤ n, w k=z k) : roll N w n = roll N z n := by
  induction n with
  | zero => rw [roll,roll,g _ le_rfl]
  | succ n ih =>
    rw [roll,roll,g _ le_rfl,ih (fun _ a => g _ (Nat.le_succ_of_le a))]

theorem roll_multiple (q : ℤ) (n N : ℕ) (w : ℕ → ℤ) :
    roll N (fun i => q*w i) n = q * roll N w n := by
  induction n with
  | zero => rw [roll,roll,Int.cast_mul]
  | succ n ih => rw [roll,roll,Int.cast_mul,ih];ring

open Polynomial in
theorem horner (P : Polynomial ℤ) (h : P.natDegree ≤ n) :
    roll N (fun k => P.coeff (n-k)) n = reduce N P := by
  have c (x : ℤ) : reduce N (C x) = (x : RingAt N) := by
    rw [show C x = (x:Polynomial ℤ) from map_intCast C x,map_intCast]
  induction n generalizing P with
  | zero =>
    rw [roll]
    exact ((congrArg (reduce N) (eq_C_of_natDegree_le_zero h)).trans (c _)).symm
  | succ n ih =>
    have e : roll N (fun k => P.coeff (n+1-k)) n = reduce N P.divX := by
      rw [← ih P.divX (by rw [natDegree_divX_eq_natDegree_tsub_one];omega)]
      apply roll_eq
      intro k a
      rw [coeff_divX,show n+1-k=n-k+1 by omega]
    have v := congrArg (reduce N) (divX_mul_X_add P)
    rw [map_add,map_mul,c] at v
    rw [roll,e,Nat.sub_self,add_comm]
    exact v

end WilliamsSSE.Paper.Scan
end
