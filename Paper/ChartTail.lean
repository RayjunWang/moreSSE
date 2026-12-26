import Paper.ChartProduct

/-!
# Factoring large return coefficients through both boundary cuts
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts.FiniteChart
open Williams.Subdivision Matrix Finset
variable {I J K : Type} {u v a b i j n : ℕ}

variable [Fintype J] [DecidableEq J] {C : Matrix J J ℕ}
  {A : ℕ → Matrix I J ℕ} {B : ℕ → Matrix J I ℕ} {Q : ℕ → Matrix I I ℕ}

theorem leave_power (h : ∀ b > j, B b = 0) (C : Matrix J J ℕ) (k : ℕ) :
    leave B C (k+j) = C^k * leave B C j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add,leave_next,h _ (by omega),add_zero,ih,pow_succ',Matrix.mul_assoc]

theorem factor (a : ∀ k > i, A k = 0) (b : ∀ k > j, B k = 0) (C : Matrix J J ℕ) :
    conv A (leave B C) (i+j) = enter A C i * leave B C j := by
  rw [conv,enter,conv,Matrix.sum_mul]
  calc
    _ = ∑ k ∈ range (i+1), A k * leave B C (i+j-k) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      rw [a k (by have := mt mem_range.mpr hk; omega),Matrix.zero_mul]
    _ = _ := by
      refine sum_congr rfl (fun k hk => ?_)
      rw [show i+j-k = i-k+j by have := mem_range.mp hk; omega,
        leave_power b,Matrix.mul_assoc]

theorem tails (a : ∀ k > u, A k = 0) (b : ∀ k > v, B k = 0)
    (q : ∀ k > u+v, Q k = 0) (C : Matrix J J ℕ) :
    Tails (expand Q A B C) u v := by
  constructor
  · intro i hi
    simp only [expand,enter_next,a _ (by omega : u < i+1),add_zero]
  · intro j hj
    simp only [expand,leave_next,b _ (by omega : v < j+1),add_zero]
  intro i hi j hj
  change Q _ + shift _ (i+j+1) = enter A C i * leave B C j
  rw [q _ (by omega),zero_add,shift]
  exact factor (fun k hk => a k (by omega)) (fun k hk => b k (by omega)) C

theorem finite (a : FiniteList A) (b : FiniteList B) (q : FiniteList Q)
    (C : Matrix J J ℕ) : ∃ d, Tails (expand Q A B C) d d := by
  obtain ⟨u,h⟩ := a
  obtain ⟨v,g⟩ := b
  obtain ⟨w,t⟩ := q
  refine ⟨u+v+w,tails ?_ ?_ ?_ C⟩
  · exact fun _ hk => h _ (by omega)
  · exact fun _ hk => g _ (by omega)
  exact fun _ hk => t _ (by omega)

end WilliamsSSE.Paper.Cuts.FiniteChart
end
