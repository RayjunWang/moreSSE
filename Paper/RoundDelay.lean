import Paper.RoundBox

/-! # Uniform orbit delays propagate through interpolation and products -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Rounding
open Matrix
variable {I J K T : Type} [Fintype I] [DecidableEq I]
  {A : Matrix I I ℚ} {X : Matrix I J ℚ} {n m d B : ℕ}

def Good (A : Matrix I I ℚ) (n : ℕ) (X : Matrix I J ℚ) := ∀ i j, 0 ≤ (A^n * X) i j

theorem convex (A : Matrix I I ℚ) (n : ℕ) : Between (Good (J:=J) A n) := by
  intro X Y h g t ht tu i j
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr tu) (h _ _)) (mul_nonneg ht (g _ _))

theorem Good.next (a : ∀ i j, 0 ≤ A i j) (v : Good A n X) : Good A (n+1) X := by
  intro i j
  rw [pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (a i k) (v k j)

theorem Good.mono (a : ∀ i j, 0 ≤ A i j) (v : Good A n X) (u : n ≤ m) : Good A m X := by
  induction m,u using Nat.le_induction with
  | base => exact v
  | succ _ _ ih => exact ih.next a

theorem corners [Fintype T] (a : ∀ i j, 0 ≤ A i j)
    (v : Matrix I J ℚ) (f : (T → ℚ) →ₗ[ℚ] Matrix I J ℚ) {x : T → ℚ}
    (h : ∀ i, |x i| ≤ B)
    (u : ∀ z : T → ℤ, (∀ i, |z i| ≤ (B:ℤ)+1) →
      ∃ n ≤ d, Good A n (v + f (fun i => (z i:ℚ)))) :
    Good A d (v+f x) := by
  refine cube (convex A d) v f h ?_
  intro z t
  obtain ⟨n,r,w⟩ := u z t
  exact w.mono a r

variable [Fintype J] [DecidableEq J] {D : Matrix J J ℚ} {Y : Matrix J K ℚ}

theorem move (h : A*X=X*D) (m : ℕ) : A^m * X = X * D^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
  | succ m ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem Good.comp (h : A*X=X*D) (u : Good A n X) (v : Good D m Y) :
    Good A (n+m) (X*Y) := by
  intro i j
  rw [pow_add,Matrix.mul_assoc,← Matrix.mul_assoc (A^m),move h,
    Matrix.mul_assoc X,← Matrix.mul_assoc,Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (u i k) (v k j)

omit [Fintype J] [DecidableEq J] in
theorem product (l : List (Matrix I I ℚ)) (h : ∀ M ∈ l, A*M=M*A ∧ Good A d M)
    (v : Good A d X) : Good A ((l.length+1)*d) (l.prod*X) := by
  induction l with
  | nil => simpa using v
  | cons M l ih =>
    obtain ⟨u,w⟩ := h M List.mem_cons_self
    rw [List.length_cons,List.prod_cons,Matrix.mul_assoc,Nat.succ_mul,add_comm]
    exact w.comp u (ih fun Y t => h Y (List.mem_cons_of_mem _ t))

end WilliamsSSE.Paper.Rounding
