import Paper.LongRows

/-! # Lower bounds allowing all intermediate orders and multiplicities -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}

theorem power (k t a h : ℕ) :
    (G t a h ^ k) x x = 1 ∧ (G t a h ^ k) y x = 0 ∧
    (G t a h ^ k) y y = 1 ∧ (G t a h ^ k) x y = k := by
  have p (U : Matrix (V t) (V t) ℕ) (i : V t) : (U * G t a h) i x = U i x := by
    simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,G,x,core]
  have q (U : Matrix (V t) (V t) ℕ) (i : V t) :
      (U * G t a h) i y = U i x + U i y := by
    simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,G,y,x,core]
  induction k with
  | zero => simp [x,y]
  | succ k ih =>
    simp only [pow_succ,p,q,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,Nat.zero_add,Nat.one_add]
    exact ⟨trivial,trivial,trivial,trivial⟩

variable {U : Matrix (V t) (V 0) ℕ} {W : Matrix (V 0) (V t) ℕ}

theorem force (p : Lag (G t a h) base U W k) : U z z = 1 ∧ W y x = 0 ∧ W y y = 1 := by
  have b := shape p.left
  obtain ⟨i,j,r,_⟩ := power k 0 0 0
  change (base ^ k) x x = 1 at i
  change (base ^ k) y x = 0 at j
  change (base ^ k) y y = 1 at r
  rw [← p.last] at i j r
  have e (u : V 0) : (W*U) u x = W u x * U z z := by
    rw [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_one]
    change W u x * U x x + (W u y * U y x + W u z * U z x) +
      (∑ i, W u (extra i) * U (extra i) x) = _
    simp only [b.xx,b.yx,b.zx,b.ex,mul_zero,sum_const_zero,add_zero]
  rw [e] at i
  have a : U z z = 1 := Nat.eq_one_of_dvd_one ⟨W x x,by rw [Nat.mul_comm];exact i.symm⟩
  rw [e,a,mul_one] at j
  refine ⟨a,j,?_⟩
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_one] at r
  change W y x * U x y + (W y y * U y y + W y z * U z y) +
    (∑ i, W y (extra i) * U (extra i) y) = 1 at r
  simpa only [j,b.yy,a,b.zy,b.ey,zero_mul,mul_zero,mul_one,sum_const_zero,zero_add,add_zero] using r

theorem lower (p : Lag (G t a h) base U W k) : paths t a h ≤ k := by
  obtain ⟨c,_,d⟩ := force p
  have i := (power k t a h).2.2.2
  rw [← p.first,Matrix.mul_apply] at i
  have b := (single_le_sum (s:=univ) (f:=fun j => U x j * W j y)
    (fun _ _ => Nat.zero_le _) (mem_univ y)).trans i.le
  rw [d,mul_one,(shape p.left).xy,c,mul_one] at b
  omega

end WilliamsSSE.Paper.Words.Long
