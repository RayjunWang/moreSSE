import Paper.MinorInverse

/-! # Explicit bit budgets for the determinant and adjugate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Pivot
open Matrix Finset
variable {m n k r t : ℕ}

def Small (t : ℕ) (Y : Z m n) : Prop := ∀ i j, (Y i j).natAbs ≤ 2^t

theorem Small.weaken {Y : Z m n} (h : Small t Y) (u : t ≤ r) : Small r Y :=
  fun i j => (h i j).trans (Nat.pow_le_pow_right (by decide) u)

theorem unit (n : ℕ) : Small 0 (1 : Z n n) := by
  intro i j
  by_cases e : i = j <;> simp [Matrix.one_apply,e]

theorem Small.sub {Y : Z m n} (h : Small t Y) (u : Fin k → Fin m) (v : Fin r → Fin n) :
    Small t (Y.submatrix u v) := fun i j => h (u i) (v j)

theorem many {f : Fin k → ℤ} (h : ∀ j, (f j).natAbs ≤ 2^t) :
    (∑ j, f j).natAbs ≤ 2^(k+t) := by
  refine (Int.natAbs_sum_le ..).trans ((sum_le_sum fun j _ => h j).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

theorem Small.mul {X : Z m k} {Y : Z k n} (h : Small t X) (v : Small r Y) :
    Small (k+(t+r)) (X*Y) := by
  intro i j
  rw [Matrix.mul_apply]
  apply many
  intro l
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul (h i l) (v l j)

theorem Small.pow {X : Z m m} (h : Small t X) (k : ℕ) :
    Small ((m+t)*k) (X^k) := by
  induction k with
  | zero => simpa only [pow_zero,mul_zero] using unit m
  | succ k ih =>
    rw [pow_succ]
    exact (ih.mul h).weaken (by rw [Nat.mul_succ]; omega)

theorem det_size {Y : Z k k} (h : Small t Y) (u : k ≤ m) :
    Y.det.natAbs ≤ 2^((m+t)*k) := by
  induction k with
  | zero => simp [det_fin_zero]
  | succ k ih =>
    rw [det_succ_row_zero]
    have q : (k+1)+(t+(m+t)*k) ≤ (m+t)*(k+1) := by rw [Nat.mul_succ]; omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) q)
    apply many
    intro i
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,pow_add]
    simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
    exact Nat.mul_le_mul (h _ _) (ih (h.sub _ _) (by omega))

theorem adj_size {Y : Z k k} (h : Small t Y) (u : k ≤ m) :
    Small ((m+t)*k) Y.adjugate := by
  intro i j
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [adjugate_fin_succ_eq_det_submatrix,Int.natAbs_mul,Int.natAbs_pow]
    simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
    exact (det_size (h.sub _ _) (Nat.le_of_succ_le u)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_succ k)))

end WilliamsSSE.Paper.Pivot
end
