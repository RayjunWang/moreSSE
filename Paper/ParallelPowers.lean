import Paper.ParallelMove

/-! # Transferring paths that have no short return at their starting vertex -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Parallel
open Williams Williams.Components WilliamsSSE.Marker Matrix
open Classical
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ}
  {x y : I} {k n p : ℕ}

theorem first_row (A : Matrix I I ℕ) (x i : I) (p : ℕ) :
    (send A x * A^p) none i = (A^(p+1)) x i := by
  rw [pow_succ']
  rfl

theorem returns (A : Matrix I I ℕ) (x : I) (p : ℕ) :
    (next A x ^ (p+1)) none none = (A^(p+1)) x x := by
  rw [next,raised,product,Matrix.mul_apply]
  simp only [first_row]
  simp [take]

theorem advance (h : (A^(p+1)) x x=0) (a : Keep A x y) :
    (next A x ^ (p+1)) none (some ⟨y,a⟩) = (A^(p+1+1)) x y := by
  rw [next,raised,product,Matrix.mul_apply,pow_succ _ (p+1),Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [first_row]
  by_cases e : i=x <;> simp [take,e,h]

theorem enter_last (h : (A^p) x x=0) (u : 3 ≤ (A^(p+1)) x y) : Keep A x y := by
  obtain ⟨i,l,r⟩ := path_split (show (A^(p+1)) x y ≠ 0 by omega)
  rw [pow_one] at r
  exact ⟨i,fun e => l (e ▸ h),r⟩

end WilliamsSSE.Paper.Parallel
end
