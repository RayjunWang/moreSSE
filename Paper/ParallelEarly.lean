import Paper.ParallelLow

/-! # Exact counts of early cycles and survival of two later cycles -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Parallel
open Williams Williams.Components WilliamsSSE.Marker Matrix
open Signed Periods Streams Growth Finset
variable {m p d j n : ℕ} {A B : Mat m m} {C : Mat n n}
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U : Matrix I I ℕ} {V : Matrix J J ℕ} {R : Matrix I J ℕ} {t : Pin I} {q : Pin J}

theorem traces_to_points (l : ∀ j, 0 < j → j ≤ n → trace (U^j) = trace (V^j))
    (d : ℕ) [NeZero d] (u : d ≤ n) : points U d = points V d := by
  suffices w : ∀ j, 0 < j → j ≤ n →
      (exacts (numbered U) j).card = (exacts (numbered V) j).card by
    rw [points,points,← exact_count,← exact_count]
    exact w d (NeZero.pos _) u
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro t e
    let _ : NeZero j := ⟨t.ne'⟩
    have v : trace (numbered U ^ j) = trace (numbered V ^ j) := by
      rw [trace_num,trace_num,l j t e]
    have a : ∑ i ∈ j.properDivisors, (exacts (numbered U) i).card =
        ∑ i ∈ j.properDivisors, (exacts (numbered V) i).card := by
      apply sum_congr rfl
      intro i f
      have g := (Nat.mem_properDivisors.mp f).2
      exact ih i g (Nat.pos_of_mem_properDivisors f) (g.le.trans e)
    rw [trace_eq_sum,trace_eq_sum,← Nat.insert_self_properDivisors (NeZero.ne j),
      sum_insert Nat.self_notMem_properDivisors,sum_insert Nat.self_notMem_properDivisors,a] at v
    exact Nat.add_right_cancel v

theorem early (c : Ample n t) (d : ℕ) [NeZero d] (u : d ≤ n) :
    orbits t.graph d = orbits t.core d := by
  have e : points t.graph d = points t.core d := by
    apply traces_to_points _ d u
    rintro (_|j) w f
    · omega
    exact low_trace t _ (c.2.2.2.1 j f)
  rw [size,size] at e
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos _) e

theorem later (c : Ample n t) (d : ℕ) [NeZero d] (u : n ≤ d) : 2 ≤ orbits t.core d := by
  obtain ⟨K,k,z,a,E,D,P,p,w,l,r,b,q⟩ := c.2.2.2.2
  have f : points E d ≤ points t.core d := (move_points w d).trans_le (below l d)
  rw [size,size] at f
  exact (many b r d (q.trans u)).trans (Nat.le_of_mul_le_mul_right f (NeZero.pos _))

end WilliamsSSE.Paper.Parallel
end
