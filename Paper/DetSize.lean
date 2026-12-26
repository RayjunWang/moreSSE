import Paper.DetAlgorithm
import Paper.MinorBits

/-! # Bit lengths of the stored coefficient vectors and intermediate products -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.IntegralDet
open Matrix Finset PowerSeries
variable {m n k j l t d N : ℕ}
open WilliamsSSE.Paper.Pivot (Small)
variable {a b : ℕ}

def itemBits (m N t : ℕ) := m+(m+(t+(m+t)*N)+t)
def coeffBits (m N t n : ℕ) := (N+1+itemBits m N t)*n

theorem offset_size {A : Mat (n+1) (n+1)} (p : Small t A) (v : n ≤ m) (w : k ≤ N) :
    (item A k).natAbs ≤ 2^itemBits m N t := by
  have c : Small t (sectionMat A) := p.sub _ _
  have r : Small t (rowBlock A) := p.sub _ _
  have z : Small t (colBlock A) := p.sub _ _
  match k with
  | 0 => simp only [item,Int.natAbs_one];exact Nat.one_le_two_pow
  | 1 =>
    rw [item,Int.natAbs_neg]
    exact le_trans (p _ _) (Nat.pow_le_pow_right (by decide) (by unfold itemBits;omega))
  | k+2 =>
    rw [item,Int.natAbs_neg,power_eq]
    exact le_trans (((r.mul (c.pow k)).mul z) 0 0) (Nat.pow_le_pow_right (by decide) (by
      unfold itemBits
      gcongr
      omega))

theorem partial_bound {u v : Fin (N+1) → ℤ} (p : ∀ i, (u i).natAbs ≤ 2^a)
    (q : ∀ i, (v i).natAbs ≤ 2^b) (i : Fin (N+1)) (s : Finset ℕ) (g : s.card ≤ N+1) :
    (∑ j ∈ s, u (restrictTo i j)*v (before i j)).natAbs ≤ 2^(N+1+(a+b)) := by
  refine le_trans (Int.natAbs_sum_le ..) ?_
  have h (j : ℕ) : (u (restrictTo i j)*v (before i j)).natAbs ≤ 2^(a+b) := by
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul (p _) (q _)
  apply le_trans (sum_le_sum (s:=s) (fun j _ => h j))
  rw [sum_const,smul_eq_mul,pow_add (2:ℕ) (N+1)]
  exact Nat.mul_le_mul_right _ (g.trans (N+1).lt_two_pow_self.le)

theorem coeff_size {A : Mat n n} (p : Small t A) (g : n ≤ m) (i : Fin (N+1)) :
    (coefficients N n A i).natAbs ≤ 2^coeffBits m N t n := by
  induction n generalizing i with
  | zero =>
    rw [coefficients_zero]
    dsimp only
    split <;> simp [coeffBits]
  | succ n ih =>
    have j : n ≤ m := by omega
    have f (l : Fin (N+1)) := offset_size p j (Nat.le_of_lt_succ l.isLt)
    have r := ih (p.sub Fin.castSucc Fin.castSucc) j
    rw [coefficients_succ,convolve,keep_eq,keep_eq]
    have w : (range (i.val+1)).card ≤ N+1 := by simp;omega
    apply le_trans (partial_bound f r i _ w)
    apply Nat.pow_le_pow_right (by decide)
    unfold coeffBits
    rw [Nat.mul_succ]
    omega

end WilliamsSSE.Paper.IntegralDet
end
