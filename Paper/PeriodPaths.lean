import Paper.PeriodMinimum
import Paper.ShortCount

/-!
# Computing least periods and the minimum cutoff on actual bilateral paths
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open PeriodEstimate Williams.Components
variable {m d N : ℕ} {A : Mat m m}

theorem fixed_count (A : Mat m m) (d : ℕ) [NeZero d] :
    Nat.card {x : (edgeGraph A).X // shift x d = x} = Matrix.trace (A^d) := by
  rw [← Nat.card_congr (periodicEquiv A d),Nat.card_eq_fintype_card,point_card]

theorem divisor_sum (A : Mat m m) (d : ℕ) [NeZero d] :
    Matrix.trace (A^d) = ∑ j ∈ d.divisors, j * orbits A j := by
  rw [Streams.trace_eq_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  let : NeZero j := ⟨(Nat.pos_of_mem_divisors hj).ne'⟩
  rw [Streams.exact_count,orbits_eq,count_orbits,orbitCount,mul_comm]

theorem fixed_orbits (A : Mat m m) (d : ℕ) [NeZero d] :
    Nat.card {x : (edgeGraph A).X // shift x d = x} =
      ∑ j ∈ d.divisors, j * orbits A j := by
  rw [fixed_count,divisor_sum]

theorem count_paths (A : Mat m m) (d : ℕ) [NeZero d] :
    Nat.card {x : (edgeGraph A).X // LeastPeriod x d} = d * orbits A d := by
  rw [actual_count,orbits_eq,count_orbits,orbitCount,mul_comm]

theorem path_minimum (a : PrimitiveGraph A) (u : ¬ (m = 1 ∧ A = 1)) :
    leastCut A ≤ N ↔ 2 ≤ N ∧ HasLongPeriods A N := by
  rw [all_later,leastCut]
  exact cutoff_iff (Primitive.quadratic_tail a u)

theorem least_period_cut (a : PrimitiveGraph A) (u : ¬ (m = 1 ∧ A = 1)) :
    IsLeast {N : ℕ | 2 ≤ N ∧ HasLongPeriods A N} (leastCut A) := by
  exact ⟨(path_minimum a u).mp le_rfl,fun _ h => (path_minimum a u).mpr h⟩

end WilliamsSSE.Paper.Conjugacy
end
