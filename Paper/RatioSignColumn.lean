import Paper.RatioSignShort

/-! # Polynomial bit length of the ratios in columns and rows -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.RatioSign
open Matrix Williams Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {V : Matrix J I ℤ}
  {m n d u v q k l : ℕ}

def ratio (n d : ℕ) := (n*d+1)^(n*n)

theorem ratio_pos (n d : ℕ) : 0 < ratio n d := pow_pos (Nat.succ_pos _) _

theorem column (hc : Good C) (r : Recurrent C) (e : Fintype.card I ≤ n)
    (v : Linear.Height C d) (i i' j : I) (a : 0 < (C ^ Linear.period n) i' i) :
    (C ^ Linear.period n) i j ≤ (ratio n d : ℤ) * (C ^ Linear.period n) i' j := by
  obtain ⟨t,ht,qt,w⟩ := overlap hc r e i i' a
  have z : Linear.Height (C^t) (ratio n d) :=
    (v.power e t).mono (Nat.pow_le_pow_right (Nat.succ_pos _) ht)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le qt
  rw [hs,pow_add,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hc.pow s x j)
  rcases (hc.pow t i x).eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (Int.natCast_nonneg _) (hc.pow t i' x)
  exact ((le_abs_self _).trans (z i x)).trans (le_mul_of_one_le_right
    (Int.natCast_nonneg _) (show 1 ≤ (C^t) i' x from w x h))

theorem row (hc : Good C) (r : Recurrent C) (e : Fintype.card I ≤ n)
    (v : Linear.Height C d) (j j' i : I) (a : 0 < (C ^ Linear.period n) j j') :
    (C ^ Linear.period n) i j ≤ (ratio n d : ℤ) * (C ^ Linear.period n) i j' := by
  have s : Recurrent Cᵀ := by
    intro j
    obtain ⟨k,b,c⟩ := r j
    exact ⟨k,b,by rwa [← Matrix.transpose_pow,Matrix.transpose_apply]⟩
  rw [← Matrix.transpose_apply (C ^ Linear.period n) j' j, Matrix.transpose_pow] at a
  have g := column (C:=Cᵀ) (fun u w => hc w u) s e (d:=d) (fun u w => v w u) j j' i a
  rwa [← Matrix.transpose_pow,Matrix.transpose_apply,Matrix.transpose_apply] at g

end WilliamsSSE.Paper.RatioSign
