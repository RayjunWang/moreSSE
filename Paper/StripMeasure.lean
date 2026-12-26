import Paper.StripWalk

/-! # Quantitative bounds from the return products -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}


def budget (A : Mat m m) (k : ℕ) := ∑ i ∈ range (k+1), mass (A^i)

theorem term_budget (A : Mat m m) (p : d ≤ k) : mass (A^d) ≤ budget A k :=
  single_le_sum (f:=fun i => mass (A^i)) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

theorem dual_budget (A : Mat m m) (k : ℕ) : budget Aᵀ k = budget A k := by
  apply sum_congr rfl
  intro i _
  rw [← transpose_pow]
  exact sum_comm

namespace Diagram
variable [DecidableEq I] (D : Diagram I A B k)

def charge (d : ℕ) (v : I) := ∑ i, ∑ j, D.go d i v * D.come d v j

theorem charge_sum (h : d ≤ k) : ∑ v, D.charge d v = mass (A^d) := by
  rw [← D.returns h,mass]
  unfold charge
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem paid (v : I) (p : D.seen v) (q : D.sent v) : 1 ≤ D.charge (D.level v) v := by
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := q
  let term := fun i j => D.go (D.level v) i v * D.come (D.level v) v j
  exact (Nat.mul_pos hi hj).trans_le
    ((single_le_sum (s:=univ) (f:=term i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (single_le_sum (s:=univ) (f:=fun a => ∑ b, term a b) (fun _ _ => Nat.zero_le _) (mem_univ i)))

theorem vertex_bound :
    ∑ v, (if D.seen v ∧ D.sent v then 1 else 0) ≤ budget A k := by
  have b (v : I) : (if D.seen v ∧ D.sent v then 1 else 0) ≤
      ∑ d ∈ range (k+1), D.charge d v := by
    split
    · rename_i e
      exact (D.paid v e.1 e.2).trans (single_le_sum (f:=fun d => D.charge d v)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le (D.bound v))))
    exact Nat.zero_le _
  apply (sum_le_sum (s:=univ) (fun i _ => b i)).trans_eq
  rw [sum_comm]
  exact sum_congr rfl fun d h => D.charge_sum (Nat.le_of_lt_succ (mem_range.mp h))

theorem up_bound {v w : I} (p : D.seen v) (q : D.sent w) :
    D.R v w ≤ budget A k := by
  by_cases g : D.R v w = 0
  · rw [g];exact Nat.zero_le _
  obtain ⟨i,h⟩ := p
  obtain ⟨j,y⟩ := q
  have b : D.R v w ≤ D.go (D.level w) i w := by
    rw [D.up (Nat.pos_of_ne_zero g),D.go_succ,Matrix.mul_apply]
    exact (Nat.le_mul_of_pos_left _ h).trans
      (single_le_sum (f:=fun a => D.go (D.level v) i a * D.R a w)
        (fun _ _ => Nat.zero_le _) (mem_univ v))
  apply b.trans
  apply (Nat.le_mul_of_pos_right _ y).trans
  apply (single_le_sum (s:=univ) (f:=fun a => D.go (D.level w) i a * D.come (D.level w) a j)
    (fun _ _ => Nat.zero_le _) (mem_univ w)).trans
  apply (le_mass (D.go (D.level w)*D.come (D.level w)) i j).trans
  rw [D.returns (D.bound _)]
  exact term_budget A (D.bound _)

theorem down_bound {v w : I} (p : D.seen v) (q : D.sent w) :
    D.S v w ≤ budget A k := by
  have r : D.dual.sent v := by
    rw [sent_iff]
    obtain ⟨i,y⟩ := p
    exact ⟨i,y⟩
  rw [← dual_budget A]
  exact D.dual.up_bound ((D.sent_iff _).mp q) r


end Diagram

end WilliamsSSE.Paper.Strip
end
