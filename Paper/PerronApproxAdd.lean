import Paper.PerronApprox

/-! # Addition and signed sums in a common dyadic scale -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}

theorem Approx.neg (p : Approx x h D z u e m) : Approx x h D (-z) (-u) e m := by
  have g : decode (-u) h e = -decode u h e := by simp [decode,neg_div]
  refine ⟨p.pos,p.alg.neg,by simp [p.real],by simpa using p.exact_size,?_,?_⟩
  · rw [g,norm_neg]; exact p.approx_size
  rw [g,show -decode u h e - -z = -(decode u h e - z) by abel,norm_neg]
  exact p.error

theorem Approx.add (p : Approx x h D z u e m) (q : Approx x h D w v e n) :
    Approx x h D (z+w) (u+v) e (m+n) := by
  have g : decode (u+v) h e = decode u h e + decode v h e := by simp [decode,add_div]
  refine ⟨p.pos,p.alg.add q.alg,by simp [p.real,q.real],?_,?_,?_⟩
  · rw [Nat.cast_add];exact (norm_add_le _ _).trans (add_le_add p.exact_size q.exact_size)
  · rw [g,Nat.cast_add]
    exact (norm_add_le _ _).trans (add_le_add p.approx_size q.approx_size)
  rw [g,add_sub_add_comm,Nat.cast_add,mul_add]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (Nat.cast_nonneg h))
  rw [add_mul]
  exact add_le_add p.error q.error

theorem Approx.sub (p : Approx x h D z u e m) (q : Approx x h D w v e n) :
    Approx x h D (z-w) (u-v) e (m+n) := by
  simpa only [sub_eq_add_neg] using p.add q.neg

theorem Approx.units (p : Approx x h D z u e m) (v : ℤˣ) :
    Approx x h D (v • z) (v • u) e m := by
  rcases Int.units_eq_one_or v with g|g
  · simpa [g] using p
  simpa [g,Units.smul_def] using p.neg

omit [Fintype J] in
theorem Approx.sum {z : J → ℂ} {u : J → ℤ} (a : 0 < h)
    (p : ∀ j, Approx x h D (z j) (u j) e m) (s : Finset J) :
    Approx x h D (∑ j ∈ s, z j) (∑ j ∈ s, u j) e (s.card*m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero x _ _ _ a
  | @insert j s g ih =>
    rw [sum_insert g,sum_insert g,card_insert_of_notMem g,add_mul,one_mul,add_comm (s.card*m)]
    exact (p j).add ih

theorem Approx.total {z : J → ℂ} {u : J → ℤ} (a : 0 < h)
    (p : ∀ j, Approx x h D (z j) (u j) e m) :
    Approx x h D (∑ j, z j) (∑ j, u j) e (Fintype.card J*m) := by
  simpa only [card_univ] using Approx.sum a p univ

end WilliamsSSE.Paper.PerronTest
end
