import Paper.FixedEnumeration

/-! # Products with no zero outer term -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}


instance properDec (R : Mat m n) (S : Mat n m) : Decidable (Proper R S) := by
  unfold Proper
  refine @Fintype.decidableForallFintype (Fin n) _ (fun j => ?_) inferInstance
  letI p : Decidable (∃ i, 0 < R i j) :=
    @Fintype.decidableExistsFintype (Fin m) _ (fun i => Nat.decLt _ _) inferInstance
  letI q : Decidable (∃ i, 0 < S j i) :=
    @Fintype.decidableExistsFintype (Fin m) _ (fun i => Nat.decLt _ _) inferInstance
  exact @instDecidableAnd _ _ p q

def outer (P : Mat m n) (Q : Mat n m) (j : Fin n) : Mat m m :=
  Matrix.of fun i k => P i j * Q j k

theorem outer_sum (P : Mat m n) (Q : Mat n m) : ∑ j, outer P Q j = P*Q := by
  ext i k
  simp only [Matrix.sum_apply,outer,Matrix.of_apply,Matrix.mul_apply]

theorem proper_iff : Proper P Q ↔ ∀ j, outer P Q j ≠ 0 := by
  constructor
  · intro e j z
    obtain ⟨⟨i,a⟩,k,b⟩ := e j
    have h : P i j * Q j k = 0 := congrArg (fun M : Mat m m => M i k) z
    exact (Nat.mul_pos a b).ne' h
  intro e j
  obtain ⟨i,h⟩ := Function.ne_iff.mp (e j)
  obtain ⟨k,p⟩ := Function.ne_iff.mp h
  change P i j * Q j k ≠ 0 at p
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp p
  exact ⟨⟨i,Nat.pos_of_ne_zero a⟩,k,Nat.pos_of_ne_zero b⟩

theorem Proper.maximum (h : Proper P Q) (b : ∀ i j, (P*Q) i j ≤ r) :
    (∀ i j, P i j ≤ r) ∧ (∀ i j, Q i j ≤ r) := by
  constructor
  · intro i j
    obtain ⟨k,q⟩ := h.left i j
    exact q.trans (b _ _)
  intro i j
  obtain ⟨k,q⟩ := h.right j i
  exact q.trans (b _ _)

end WilliamsSSE.Paper.Words
end
