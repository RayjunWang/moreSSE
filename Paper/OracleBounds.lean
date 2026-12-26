import Paper.FixedEnumeration

/-! # Executable finite tests for the local tables -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Recognize
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open Signed LocalTest Tables Matrix Finset
variable {m n r k d b : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m}


def finiteAll {I : Type} [Fintype I] {P : I → Prop} (t : DecidablePred P) :
    Decidable (∀ i, P i) := @Fintype.decidableForallFintype _ P t _

def both {p q : Prop} (x : Decidable p) (y : Decidable q) : Decidable (p ∧ q) :=
  @instDecidableAnd p q x y

def matrixAll {q : ℕ} {P : Mat m n → Prop} (t : DecidablePred P) :
    Decidable (∀ X, Bounded q X → P X) := by
  refine decidable_of_iff (∀ x : Words.Entry m n q, P (Words.read x)) ⟨?_,?_⟩
  · intro a X h
    exact a (Words.enter X h)
  · intro a x
    exact a _ (fun i j => Nat.le_of_lt_succ (x i j).isLt)

def matrixSome {q : ℕ} {P : Mat m n → Prop} (t : DecidablePred P) :
    Decidable (∃ X, Bounded q X ∧ P X) := by
  refine decidable_of_iff (∃ x : Words.Entry m n q, P (Words.read x)) ⟨?_,?_⟩
  · rintro ⟨x,a⟩
    exact ⟨_,fun i j => Nat.le_of_lt_succ (x i j).isLt,a⟩
  · rintro ⟨X,h,a⟩
    exact ⟨Words.enter X h,a⟩

def allBelow {q : ℕ} {P : ℕ → Prop} (t : DecidablePred P) :
    Decidable (∀ x < q, P x) :=
  decidable_of_iff (∀ x : Fin q, P x.val)
    ⟨fun h x a => h ⟨x,a⟩,fun h x => h x x.isLt⟩

open Periods in
theorem enough_points (d : ℕ) [NeZero d] (A : Mat m m) (k : ℕ) :
    k ≤ count d A ↔ ∃ X : Mat k d, Bounded m X ∧
      ∃ Y : Mat k d, Bounded (Periods.ceiling A) Y ∧ Periods.Tables A X Y := by
  rw [Periods.count_iff]
  exact ⟨fun ⟨x,y,p,q,t⟩ => ⟨x,p,y,q,t⟩,fun ⟨x,p,y,q,t⟩ => ⟨x,y,p,q,t⟩⟩

def atLeast (d : ℕ) [NeZero d] (A : Mat m m) (k : ℕ) : Decidable (k ≤ Periods.count d A) := by
  refine @decidable_of_iff _ _ (enough_points d A k).symm ?_
  apply matrixSome
  intro X
  apply matrixSome
  intro Y
  unfold Periods.Tables
  refine both ?_ (both ?_ ?_)
  · apply finiteAll; intro i; apply finiteAll; intro j; infer_instance
  · apply finiteAll; intro i; apply finiteAll; intro t; infer_instance
  · apply finiteAll; intro i; apply finiteAll; intro l; infer_instance

instance smallDec (A : Mat m m) (L : List ℕ) : Decidable (Periods.small L A) := by
  apply allBelow
  intro j
  letI := atLeast (j+1) A (L.getD j 0 + 1)
  exact decidable_of_iff (¬ L.getD j 0 + 1 ≤ Periods.count (j+1) A) (by omega)

end WilliamsSSE.Paper.Recognize
