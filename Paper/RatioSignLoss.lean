import Paper.RatioSignColumn

/-! # Cancellation for positive blocks with bounded ratios -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.RatioSign
open Matrix Williams Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {V : Matrix J I ℤ}
  {m n d u v q k l : ℕ}

def Balanced (C : Matrix I I ℤ) (D : Matrix J J ℤ) (b : ℤ) :=
  ∀ i i' k l j j', C i k * D l j ≤ b * (C i' k * D l j')

omit [DecidableEq I] [DecidableEq J] in
theorem cross {b : ℤ} (h : Balanced C D b) (hw : Good Z)
    (i i' : I) (j j' : J) : (C * Z * D) i j ≤ b * (C * Z * D) i' j' := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  apply Finset.sum_le_sum
  intro k _
  have t := mul_le_mul_of_nonneg_right (h i i' k l j j') (hw k l)
  linarith only [t]

omit [DecidableEq I] [DecidableEq J] in
theorem loses {b : ℤ} (hb : 1 ≤ b)
    (h : Balanced C D b) (hneg : ¬ Bright (C * Z * D)) (i : I) (j : J) :
    (C * mag Z * D) i j ≤ b^2 * ((C * mag Z * D) i j - (C * Z * D) i j) := by
  unfold Bright at hneg
  push Not at hneg
  obtain ⟨k, l, hkl⟩ := hneg
  have ht := cross h (mag_good Z) i k j l
  have hw : Good (mag Z - Z) :=
    fun a t => sub_nonneg.mpr (le_abs_self (Z a t))
  have hu := cross h hw k i l j
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.sub_apply] at hu
  have hv := mul_le_mul_of_nonneg_left
    (le_trans (show (C * mag Z * D) k l ≤ (C * mag Z * D) k l - (C * Z * D) k l by omega) hu) (show 0 ≤ b by omega)
  rw [← mul_assoc, ← sq] at hv
  exact ht.trans hv

/-- If no strict common sign has appeared, multiplication at both
ends loses a definite part of the bound obtained from absolute values. -/
theorem cancellation {b : ℤ} (hc : Bright C) (hd : Bright D) (hb : 1 ≤ b)
    (h : Balanced C D b) (hnu : ¬ Uniform (C * Z * D)) (a : ℕ) :
    Lower (((a : ℤ) + 1 + b^2) • mag (C * Z * D))
          (((a : ℤ) + b^2) • (C * mag Z * D)) := by
  have hn : ¬ Bright (C * (-Z) * D) := by
    rw [Matrix.mul_neg, Matrix.neg_mul]
    exact fun q => hnu (Or.inr q)
  intro i j
  have hh : (C * mag Z * D) i j ≤
      b^2 * ((C * mag Z * D) i j - |(C * Z * D) i j|) := by
    rcases le_total 0 ((C * Z * D) i j) with h1|h1
    · rw [abs_of_nonneg h1]
      exact loses hb h (fun q => hnu (Or.inl q)) i j
    · have hz := loses hb h hn i j
      have hem : mag (-Z) = mag Z := by ext; simp
      rw [hem, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply] at hz
      rw [abs_of_nonpos h1]
      exact hz
  have hc' := two_steps hc.good hd.good Z i j
  rw [mag_apply] at hc'
  simp only [Matrix.smul_apply, smul_eq_mul, mag_apply]
  have hv := mul_le_mul_of_nonneg_left hc' (show 0 ≤ (a : ℤ) by omega)
  linarith only [hv, hc', hh]
theorem losses {b : ℤ} (hc : Bright C) (hd : Bright D) (hb : 1 ≤ b)
    (h : Balanced C D b) (n : ℕ)
    (hu : ¬ Uniform (C ^ n * Z * D ^ n)) :
    Lower (((n : ℤ) + b^2) • mag (C ^ n * Z * D ^ n))
          ((b^2) • (C ^ n * mag Z * D ^ n)) := by
  induction n with
  | zero => simp [Lower]
  | succ n ih =>
    rw [both_step] at hu
    have prev := ih (fun q => hu (propagate hc hd q))
    have h1 := (prev.left hc.good).right hd.good
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul] at h1
    rw [both_step, both_step _ _ (mag Z), Nat.cast_succ]
    exact (cancellation hc hd hb h hu n).trans h1
end WilliamsSSE.Paper.RatioSign
