import Paper.TrimWord
import Paper.MassBound

/-! # Explicit bounds on nonzero rank-one summands -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}
open Finset
variable {I J K : Type}


theorem contribution (P : Mat m n) (Q : Mat n m) (i : Fin m) (j : Fin n) (k : Fin m) :
    P i j * Q j k ≤ (P*Q) i k :=
  single_le_sum (f:=fun x => P i x * Q x k) (fun _ _ => Nat.zero_le _) (mem_univ j)

theorem Proper.columns (b : Proper P Q) : n ≤ mass (P*Q) := by
  have pos (j : Fin n) : 1 ≤ ∑ i, ∑ k, P i j * Q j k := by
    obtain ⟨⟨i,u⟩,⟨k,v⟩⟩ := b j
    exact (Nat.mul_pos u v).trans_le
      ((single_le_sum (s:=univ) (f:=fun k => P i j * Q j k)
        (fun _ _ => Nat.zero_le _) (mem_univ k)).trans
       (single_le_sum (s:=univ) (f:=fun i => ∑ k, P i j * Q j k)
        (fun _ _ => Nat.zero_le _) (mem_univ i)))
  have t := sum_le_sum (s:=univ) (fun j _ => pos j)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at t
  apply t.trans_eq
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem Proper.left (b : Proper P Q) (i : Fin m) (j : Fin n) :
    ∃ k, P i j ≤ (P*Q) i k := by
  obtain ⟨k,p⟩ := (b j).2
  exact ⟨k,(Nat.le_mul_of_pos_right _ p).trans (contribution P Q _ _ _)⟩

theorem Proper.right (b : Proper P Q) (i : Fin m) (j : Fin n) :
    ∃ k, Q j i ≤ (P*Q) k i := by
  obtain ⟨k,p⟩ := (b j).1
  exact ⟨k,(Nat.le_mul_of_pos_left _ p).trans (contribution P Q _ _ _)⟩

theorem Proper.bounds (b : Proper P Q) :
    n ≤ mass (P*Q) ∧ (∀ i j, P i j ≤ mass (P*Q)) ∧ (∀ i j, Q i j ≤ mass (P*Q)) := by
  refine ⟨b.columns,fun i j => ?_,fun j i => ?_⟩
  · obtain ⟨k,h⟩ := b.left i j
    exact h.trans (le_mass _ i k)
  · obtain ⟨k,h⟩ := b.right i j
    exact h.trans (le_mass _ k i)

end WilliamsSSE.Paper.Words
