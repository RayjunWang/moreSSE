import Paper.ParallelCount

/-! # Traces below the first return to the marker -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Parallel
open Williams Williams.Components WilliamsSSE.Marker Matrix
open Signed Periods Streams Growth Finset
variable {m p d j n : ℕ} {A B : Mat m m} {C : Mat n n}
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U : Matrix I I ℕ} {V : Matrix J J ℕ} {R : Matrix I J ℕ} {t : Pin I} {q : Pin J}

theorem through_mark (t : Pin I) (n : ℕ) (i j : I)
    (w : (t.graph^n) (some i) (some j) ≠ (t.core^n) i j) :
    ∃ a b, a+b=n ∧ (t.graph^a) (some i) none ≠ 0 ∧ (t.graph^b) none (some j) ≠ 0 := by
  induction n generalizing j with
  | zero =>
    simp [Matrix.one_apply] at w
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_option] at w
    by_cases h : (t.graph^n) (some i) none * t.graph none (some j) = 0
    · rw [h,zero_add] at w
      by_contra no
      apply w
      apply sum_congr rfl
      intro y _
      by_cases g : t.core y j=0
      · change _ * t.core y j = _
        rw [g,mul_zero,mul_zero]
      by_cases eq : (t.graph^n) (some i) (some y) = (t.core^n) i y
      · rw [eq]; rfl
      obtain ⟨a,b,e,f,k⟩ := ih y eq
      apply False.elim
      exact no ⟨a,b+1,by omega,f,by rw [pow_succ]; exact Components.through k (show t.graph (some y) (some j) ≠ 0 from g)⟩
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
    exact ⟨n,1,rfl,a,by rw [pow_one]; exact b⟩

theorem low_trace (t : Pin I) (d : ℕ) (e : t.visits d = 0) :
    trace (t.graph^d) = trace (t.core^d) := by
  rw [Matrix.trace,Matrix.trace,Fintype.sum_option]
  change t.visits d + _ = _
  rw [e,zero_add]
  apply sum_congr rfl
  intro i _
  by_contra w
  obtain ⟨a,b,g,h,u⟩ := through_mark t d i i w
  exact path_join u h (by rw [add_comm,g]; exact e)

theorem trace_num (A : Matrix I I ℕ) (d : ℕ) :
    trace (numbered A ^ d) = trace (A^d) := by
  rw [numbered,← reindex_pow]
  exact Equiv.sum_comp (num I) fun i => (A^d) i i

end WilliamsSSE.Paper.Parallel
end
