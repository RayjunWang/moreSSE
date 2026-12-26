import Paper.RootTrace

/-!
# Bounding every term of the trace, with multiplicity
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

theorem sum_bound (l : Multiset ℂ) {s : ℝ} (h : ∀ z ∈ l, ‖z‖ ≤ s) (k : ℕ) :
    ‖(l.map (fun z => z^k)).sum‖ ≤ l.card * s^k := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm ((l.card : ℝ) * s^k)]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ (ih ?_))
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h _ (Multiset.mem_cons_self _ _)) _
    · exact fun z hz => h z (Multiset.mem_cons_of_mem hz)

theorem trace_bound {s : ℝ} (h : ∀ z ∈ M.charpoly.roots, ‖z‖ ≤ s) (hk : 0 < k) :
    ‖trace (M^k)‖ ≤ Fintype.card I * s^k := by
  rw [trace_formula M hk,spectralSum]
  have a := sum_bound M.charpoly.roots h k
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,Matrix.charpoly_natDegree_eq_dim] at a
  exact a

end WilliamsSSE.Paper.PeriodEstimate
end
