import Paper.ChartBoundary

/-!
# Exact recovery of every return coefficient after moving to a finite cut
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts.FiniteChart
open Williams.Subdivision Matrix Finset
variable {I J K : Type} {u v a b i j n : ℕ}

variable [Fintype J] [DecidableEq J] {P : Chart I J}

theorem recover_return (h : Tails P u v) (n : ℕ) :
    (recover P u v).F n = P.F n := by
  cases n with
  | zero => simp [recover,expand,direct,shift]
  | succ n =>
    change direct P u v (n+1) +
      shift (conv (atTime u (P.enter u)) (recover P u v).leave) (n+1) = _
    rw [direct,shift,conv_single]
    by_cases a : u ≤ n
    · rw [if_pos a]
      by_cases b : v ≤ n-u
      · rw [if_neg (by omega),zero_add,recover_leave h b,
          ← h.through u le_rfl (n-u) b,Nat.add_sub_of_le a]
      have e : (recover P u v).leave (n-u) = 0 := by
        change leave (atTime v (P.leave v)) P.graph (n-u) = 0
        rw [single_leave,if_neg b]
      rw [if_pos (by omega),e,Matrix.mul_zero,add_zero]
    rw [if_neg a,if_pos (by omega),add_zero]

theorem recover_all (h : Tails P u v) :
    (recover P u v).F = P.F ∧
    (∀ i ≥ u, (recover P u v).enter i = P.enter i) ∧
    (∀ j ≥ v, (recover P u v).leave j = P.leave j) ∧
    (recover P u v).graph = P.graph ∧ FiniteList (cut P u v) :=
  ⟨funext (recover_return h),fun _ e => recover_enter h e,fun _ e => recover_leave h e,
    rfl,cut_finite P u v⟩

omit [Fintype J] [DecidableEq J] in
theorem cut_series_inputs (P : Chart I J) (u v n : ℕ) :
    cut P u v n = fromBlocks (direct P u v n) (atTime u (P.enter u) n)
      (atTime v (P.leave v) n) (atTime 0 P.graph n) :=
  blocks P u v n

end WilliamsSSE.Paper.Cuts.FiniteChart
end
