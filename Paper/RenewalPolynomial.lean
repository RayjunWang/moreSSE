import Paper.RenewalTail

/-! # An explicit family of return polynomials -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}

def seriesOf (p : ℕ → ℕ) (m : ℕ) : Z :=
  ∑ j : Fin (m+1), C (p (j.val+1) : ℤ) * X^(j.val+1)

theorem series_coeff (p : ℕ → ℕ) (m i : ℕ) :
    (seriesOf p m).coeff (i+1) = if i < m+1 then (p (i+1) : ℤ) else 0 := by
  simp only [seriesOf,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Nat.succ.injEq]
  by_cases e : i < m+1
  · rw [if_pos e,Finset.sum_eq_single_of_mem (⟨i,e⟩ : Fin (m+1)) (mem_univ _)]
    · simp
    intro j _ hj
    rw [if_neg (fun v => hj (Fin.ext v.symm)),mul_zero]
  rw [if_neg e]
  exact sum_eq_zero fun j _ => by rw [if_neg (by omega),mul_zero]

theorem series_constant (p : ℕ → ℕ) (m : ℕ) : (seriesOf p m).coeff 0 = 0 := by
  simp [seriesOf,coeff_X_pow]

def window (h k : ℕ) : Z :=
  C 3 * (X^h * ∑ j ∈ range k, X^j) + X^k - X^(k+1)

theorem window_coeff (h k i : ℕ) :
    (window h k).coeff i =
      (if h ≤ i ∧ i < h+k then 3 else 0) +
        (if i = k then 1 else 0) - (if i = k+1 then 1 else 0) := by
  rw [window,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,coeff_X_pow,
    finsetSum_coeff]
  simp only [coeff_X_pow,sum_ite_eq,mem_range]
  split_ifs <;> omega

def weights (h k i : ℕ) := ((window h k).coeff i).toNat

structure Width (h k : ℕ) : Prop where
  min : 3 ≤ h
  length : h+h ≤ k

theorem lower (a : h ≤ i) (b : i < h+k) :
    2 ≤ (window h k).coeff i := by
  rw [window_coeff,if_pos ⟨a,b⟩]
  split_ifs <;> omega

theorem Width.zero (q : Width h k) (a : i < h ∨ h+k ≤ i) :
    (window h k).coeff i = 0 := by
  have := q.min
  have := q.length
  rw [window_coeff]
  split_ifs <;> omega

theorem Width.band (q : Width h k) : Band h (h+k-2) (weights h k) where
  pos := by have := q.min; omega
  wide := by have := q.length; omega
  blank _ e := by rw [weights,q.zero (.inl e)]; simp
  many _ e v := by
    have := q.min
    have := lower (k:=k) e (by omega)
    unfold weights
    omega

theorem Width.identity (q : Width h k) :
    seriesOf (weights h k) (h+k-2) = window h k := by
  have := q.min
  ext (_|i)
  · rw [series_constant,q.zero (.inl (by omega))]
  rw [series_coeff]
  by_cases v : h ≤ i+1 ∧ i+1 < h+k
  · have r := lower (k:=k) v.1 v.2
    rw [if_pos (by omega),weights,Int.toNat_of_nonneg (by omega)]
  rw [weights,q.zero (by omega)]
  simp

end WilliamsSSE.Paper.Renewal
end
