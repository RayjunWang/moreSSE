import Paper.Coordinates

/-!
# A common polynomial-bit modulus for the signed finite sums

This bound comes directly from the finite differences in the formal
decision proof. It works on both rectangles of an arbitrary integer step
and does not require sharpness of a modulus for the pivot formula.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Counting
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.LocalTest WilliamsSSE.Patterns
open Finset

variable {N m n : ℕ}

def index (N : ℕ) := Differences.modulus (SG.Vector N) ((SG.plan N).patterns.degree+1)

theorem arity (N : ℕ) (i : Fin N) :
    @Fintype.card _ ((SG.plan N).patterns.fin i) = 2*(i.val+1) := by
  change Fintype.card (Fin (i.val+1) ⊕ Fin (i.val+1)) = _
  rw [Fintype.card_sum,Fintype.card_fin]
  omega

theorem degree (N : ℕ) : (SG.plan N).patterns.degree = 4*N := by
  apply le_antisymm
  · rw [Family.degree]
    refine Finset.sup_le fun i _ => ?_
    rw [arity N i]
    have h : i.val < N := i.isLt
    omega
  · cases N with
    | zero => simp
    | succ N =>
      have h := (SG.plan (N+1)).patterns.bound (Fin.last N)
      rw [arity,Fin.val_last] at h
      omega

theorem modulus (N : ℕ) : index N + 1 = N.factorial ^ (4*N+1) := by
  rw [index,Differences.modulus_eq,Layers.vectors_card,degree]

def bits (N : ℕ) := N*N*(4*N+1)

theorem factorial (N : ℕ) : N.factorial ≤ 2^(N*N) := by
  have h : N ≤ 2^N := Nat.lt_two_pow_self.le
  rw [pow_mul]
  exact (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left h N)

theorem width (N : ℕ) : index N+1 ≤ 2^bits N := by
  rw [modulus,bits,pow_mul]
  exact Nat.pow_le_pow_left (factorial N) _

theorem residues (N : ℕ) (P P' : Rect m n) (Q Q' : Rect n m)
    (a : modM (index N) P = modM (index N) P')
    (b : modM (index N) Q = modM (index N) Q') :
    (SG.rule N).cost P Q = (SG.rule N).cost P' Q' := SG.periodic N _ _ _ _ a b

theorem nonnegative (N : ℕ) (P : Rect m n) (Q : Rect n m) :
    (SG.rule N).cost P Q =
      (SG.rule N).cost (ints (reduce (index N) P)) (ints (reduce (index N) Q)) :=
  residues N _ _ _ _ (mod_reduce _ P).symm (mod_reduce _ Q).symm

theorem size (N : ℕ) (P : Rect m n) (i : Fin m) (j : Fin n) :
    reduce (index N) P i j < 2^bits N :=
  (Nat.lt_succ_of_le (bounded (index N) P i j)).trans_le (width N)

theorem patterns (N : ℕ) (P : Rect m n) (Q : Rect n m) :
    (SG.rule N).cost P Q =
      ∑ i : Fin N, total (Periods.statistic (SG.rotation N (i.val+1)) (SG.sign N (i.val+1)))
        (reduce (index N) P) (reduce (index N) Q) := rfl

end WilliamsSSE.Paper.Counting
end
