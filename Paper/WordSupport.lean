import Paper.WordEssential

/-! # Boundary reachability through an essential endpoint -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}


theorem boundary_returns (p : Products A B k P Q) (q : Products B C l U V) :
    B^(k+l) = B^l * Q * P ∧
    C^(k+l)*V = (V * B^l * Q) * P ∧ U*C^(k+l) = Q * (P * (B^l * U)) := by
  have a : B^(k+l) = B^l * Q * P := by
    rw [Nat.add_comm k l,pow_add,Matrix.mul_assoc,p.lag.last]
  refine ⟨a,?_,?_⟩
  · rw [commute q.lag.right,a]
    simp only [Matrix.mul_assoc]
  rw [← commute q.lag.left,pow_add,← p.lag.last]
  simp only [Matrix.mul_assoc]

theorem boundary_support (p : Products A B k P Q) (q : Products B C l U V)
    (b : Proper C C) (i : Fin n) :
    ((∃ j, 0 < V j i) → ∃ j, 0 < P j i) ∧
    ((∃ j, 0 < U i j) → ∃ j, 0 < Q i j) := by
  obtain ⟨_,a,c⟩ := boundary_returns p q
  have f := b.powers (k+l)
  constructor
  · rintro ⟨j,e⟩
    obtain ⟨u,h⟩ := (f j).1
    have t : 0 < (C^(k+l)*V) u i := pos_mul.mpr ⟨j,h,e⟩
    rw [a] at t
    obtain ⟨v,_,x⟩ := pos_mul.mp t
    exact ⟨v,x⟩
  rintro ⟨j,e⟩
  obtain ⟨u,h⟩ := (f j).2
  have t : 0 < (U*C^(k+l)) i u := pos_mul.mpr ⟨j,e,h⟩
  rw [c] at t
  obtain ⟨v,x,_⟩ := pos_mul.mp t
  exact ⟨v,x⟩

end WilliamsSSE.Paper.Words
end
