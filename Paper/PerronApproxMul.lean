import Paper.PerronApproxAdd

/-! # Products and powers with explicit bounds -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}

theorem Approx.mul (p : Approx x h D z u e m) (q : Approx x h D w v f n) :
    Approx x h D (z*w) (u*v) (e+f) ((Fintype.card I+2)*m*n) := by
  have g : decode (u*v) h (e+f) = decode u h e * decode v h f := by
    rw [decode,decode,decode,Int.cast_mul,pow_add,div_mul_div_comm]
  have s : (m:ℝ)*n ≤ ↑((Fintype.card I+2)*m*n) := by
    exact_mod_cast Nat.mul_le_mul_right n (Nat.le_mul_of_pos_left m
      (show 0 < Fintype.card I+2 by omega))
  refine ⟨p.pos,(p.alg.mul q.alg).up (by gcongr;omega),by simp [Complex.mul_im,p.real,q.real],?_,?_,?_⟩
  · rw [norm_mul]; exact (mul_le_mul p.exact_size q.exact_size
      (norm_nonneg _) (Nat.cast_nonneg _)).trans s
  · rw [g,norm_mul]; exact (mul_le_mul p.approx_size q.approx_size
      (norm_nonneg _) (Nat.cast_nonneg _)).trans s
  rw [g,show decode u h e * decode v h f - z*w =
    (decode u h e - z)*decode v h f + z*(decode v h f - w) by ring]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (Nat.cast_nonneg h))
  rw [add_mul,norm_mul,norm_mul,mul_right_comm _ ‖decode v h f‖,mul_assoc ‖z‖]
  apply le_trans (add_le_add
    (mul_le_mul p.error q.approx_size (norm_nonneg _) (by positivity))
    (mul_le_mul p.exact_size q.error (by positivity) (by positivity)))
  push_cast
  nlinarith [show 0 ≤ (D:ℝ)*Fintype.card I*m*n by positivity]

theorem Approx.pow (p : Approx x h D z u e m) (k : ℕ) :
    Approx x h D (z^k) (u^k) (e*k) (((Fintype.card I+2)*m)^k) := by
  induction k with
  | zero => simpa using Approx.one x D 0 p.pos
  | succ k ih =>
    rw [pow_succ',pow_succ',pow_succ' ((Fintype.card I+2)*m),mul_add,mul_one,add_comm (e*k)]
    exact p.mul ih

omit [Fintype J] in
theorem Approx.product {z : J → ℂ} {u : J → ℤ} (a : 0 < h)
    (p : ∀ j, Approx x h D (z j) (u j) e m) (s : Finset J) :
    Approx x h D (∏ j ∈ s, z j) (∏ j ∈ s, u j) (e*s.card) (((Fintype.card I+2)*m)^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Approx.one x D 0 a
  | @insert j s g ih =>
    rw [prod_insert g,prod_insert g,card_insert_of_notMem g,pow_succ',mul_add,mul_one,add_comm (e*s.card)]
    exact (p j).mul ih

end WilliamsSSE.Paper.PerronTest
end
