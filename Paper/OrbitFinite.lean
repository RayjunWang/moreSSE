import Paper.OrbitRepresent

/-! # Finite sums and products on the same eigenline -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}

theorem Rep.zero (x : I → ℂ) (m : ℕ) : Rep x 0 m := by
  simpa using Rep.integer x 0 (m:=m) (by simp)

theorem Rep.one (x : I → ℂ) : Rep x 1 1 := by
  simpa using Rep.integer x 1 (m:=1) (by decide)

theorem Rep.neg (p : Rep x a m) : Rep x (-a) m := by simpa using (Rep.zero x 0).sub p

theorem Rep.units (p : Rep x a m) (u : ℤˣ) : Rep x (u • a) m := by
  rcases Int.units_eq_one_or u with h|h
  · simpa [h] using p
  simpa [h,Units.smul_def] using p.neg

theorem Rep.pow (p : Rep x a m) (n : ℕ) : Rep x (a^n) ((Fintype.card I*m)^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact Rep.one x
  | succ n ih =>
    rw [pow_succ',pow_succ' (Fintype.card I*m)]
    exact p.mul ih

omit [Fintype I] in
theorem lift_sum (M : J → Matrix I I ℤ) : liftInt (∑ j, M j) = ∑ j, liftInt (M j) := by
  ext
  simp [liftInt,Matrix.sum_apply]

theorem Rep.sum {f : J → ℂ} (p : ∀ j, Rep x (f j) m) :
    Rep x (∑ j, f j) (Fintype.card J*m) := by
  choose M h w using p
  refine ⟨∑ j, M j,height_sum h,?_⟩
  rw [lift_sum,Matrix.sum_mulVec,Finset.sum_smul]
  exact sum_congr rfl (fun j _ => w j)

omit [Fintype J] in
theorem Rep.product {f : J → ℂ} (p : ∀ j, Rep x (f j) m) (s : Finset J) :
    Rep x (∏ j ∈ s, f j) ((Fintype.card I*m)^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,pow_zero]; exact Rep.one x
  | @insert j s w ih =>
    rw [prod_insert w,card_insert_of_notMem w,pow_succ']
    exact (p j).mul ih

end WilliamsSSE.Paper.Orbit
end
