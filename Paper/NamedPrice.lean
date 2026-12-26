import Paper.SignedVector

/-! # Computable rotation and inversion statistics -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Orders Patterns
variable [NeZero d] {G : Type} [AddCommGroup G] {X₁ Y₁ : Type}
  [LinearOrder X₁] [LinearOrder Y₁]

def earlier (x y : Lex (Fin d → X₁)) : Bool :=
  decide (∃ i, (∀ j, j < i → ofLex x j=ofLex y j) ∧ ofLex x i < ofLex y i)

omit [NeZero d] in
theorem earlier_iff (x y : Lex (Fin d → X₁)) : earlier x y = true ↔ x<y := by
  rw [earlier,decide_eq_true_eq]
  rfl

def moves (pay : Fin d → G) (x : Fin d → Lex (Fin d → X₁)) (y : Fin d → Lex (Fin d → Y₁)) : G :=
  ∑ t, if (∀ i, i ≠ 0 → earlier (x 0) (x i)) ∧ (∀ i, i ≠ t → earlier (y t) (y i)) then pay t else 0

def turns (pay : Fin d → G) (x : Track d U V) : G :=
  if ∀ i, (x i).dst=(x (i+1)).src then moves pay (Orders.rank (front x)) (Orders.rank (back x))
  else 0

def reversed (x x' : Fin d → Lex (Fin d → X₁)) (y y' : Fin d → Lex (Fin d → Y₁)) : Bool :=
  decide ((∀ i, i ≠ 0 → earlier (x 0) (x i)) ∧ (∀ i, i ≠ 0 → earlier (x' 0) (x' i)) ∧ earlier (x 0) (x' 0) ∧
    ∃ u v, (∀ i, i ≠ u → earlier (y u) (y i)) ∧ (∀ i, i ≠ v → earlier (y' v) (y' i)) ∧ earlier (y' v) (y u))

def inversions (pay : G) (x y : Track d U V) : G :=
  if (∀ i, (x i).dst=(x (i+1)).src) ∧ (∀ i, (y i).dst=(y (i+1)).src) ∧
    reversed (Orders.rank (front x)) (Orders.rank (front y)) (Orders.rank (back x)) (Orders.rank (back y))
  then pay else 0

theorem same_ite {P Q : Prop} {p : Decidable P} {q : Decidable Q} {α : Type} {x y : α}
    (h : P ↔ Q) : @ite α P p x y = @ite α Q q x y := by
  obtain rfl := propext h
  rw [Subsingleton.elim p q]

theorem moves_eq (pay : Fin d → G) (x : Fin d → Lex (Fin d → X₁)) (y : Fin d → Lex (Fin d → Y₁)) :
    moves pay x y = motion pay x y := by
  unfold moves motion Least
  apply Finset.sum_congr rfl
  intro i _
  apply same_ite
  simp only [earlier_iff]
  exact Iff.rfl

theorem turns_eq (pay : Fin d → G) (x : Track d U V) : turns pay x = charge pay x := by
  unfold turns charge Closed
  simp only [moves_eq]
  congr 1

theorem inversions_eq (pay : G) (x y : Track d U V) : inversions pay x y = parity pay x y := by
  unfold inversions reversed parity Closed Inverts Least
  apply same_ite
  simp only [decide_eq_true_eq,earlier_iff]
  exact Iff.rfl

end WilliamsSSE.Paper.Named
end
