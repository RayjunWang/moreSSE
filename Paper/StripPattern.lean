import Paper.StripAffine
import Paper.FixedEnumeration

/-! # A finite template with variables only on the allowed crossings -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Strip
open LinearSets Matrix Finset WilliamsSSE.Paper.Words
open WilliamsSSE.Signed (Mat)
variable {I M : Type} [AddCommMonoid M] {f : I → Prop}
  {X Y : Rect I I} {m n r k c : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}


abbrev Port (r : ℕ) := Bool × Fin r × Fin r
abbrev Input (r : ℕ) := Port r → ℕ

structure Pattern (m n k c r : ℕ) where
  height : Fin r → Fin (k+1)
  left : Fin m → Fin r
  right : Fin n → Fin r
  color : Fin r → Bool
  entry : Bool → Entry r r c

instance : Fintype (Pattern m n k c r) :=
  Fintype.ofEquiv ((Fin r → Fin (k+1)) × (Fin m → Fin r) × (Fin n → Fin r) ×
    (Fin r → Bool) × (Bool → Entry r r c))
    { toFun := fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩
      invFun := fun a => (a.height,a.left,a.right,a.color,a.entry)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

namespace Pattern
variable (q : Pattern m n k c r)

def level (i : Fin r) := (q.height i).val
def flag (i : Fin r) := q.color i = true

def grade (b : Bool) (i j : Fin r) : Bool :=
  if b then q.level j == q.level i + 1 else q.level i == q.level j + 1

def fixed (b : Bool) : Mat r r := of fun i j =>
  if q.grade b i j ∧ q.color i = q.color j then (q.entry b i j).val else 0

def moving (b : Bool) (x : Input r) : Mat r r := of fun i j =>
  if q.grade b i j ∧ q.color i = false ∧ q.color j = true then x (b,i,j) else 0

def matrix (b : Bool) : Arrow q.flag (Input r) where
  base := q.fixed b
  dir := {
    toFun := q.moving b
    map_zero' := by ext i j;simp [moving]
    map_add' := by
      intro x y
      ext i j
      simp only [moving,of_apply,Pi.add_apply,Matrix.add_apply]
      split <;> simp
  }
  base_ok := by
    intro i j p h
    by_cases e : q.color i = q.color j
    · exact e.symm.trans h
    simp [fixed,e] at p
  dir_ok := by
    intro x i j p
    change 0 < q.moving b x i j at p
    simp only [moving,of_apply] at p
    split at p
    · rename_i a
      exact ⟨by simp [flag,a.2.1],a.2.2⟩
    omega

def up (x : Input r) := (q.matrix true).eval x
def down (x : Input r) := (q.matrix false).eval x

theorem eval_matrix (b : Bool) (x : Input r) (i j : Fin r) :
    (q.matrix b).eval x i j = q.fixed b i j + q.moving b x i j := rfl

theorem right_grade (x : Input r) : Up q.level (q.up x) := by
  intro i j p
  by_contra h
  simp [up,eval_matrix,fixed,moving,grade,h] at p

theorem left_grade (x : Input r) : Down q.level (q.down x) := by
  intro i j p
  by_contra h
  simp [down,eval_matrix,fixed,moving,grade,h] at p

def Good := AtLevel q.level 0 q.left ∧ AtLevel q.level k q.right

def test (y : Fin r → ℕ) (a : ℕ) (e : Fin m → Fin r) : Prop :=
  (∀ i j, e i = e j → i = j) ∧ (∀ i, y (e i) = a) ∧
    (∀ i, y i = a → ∃ j, e j = i)

instance test_dec (y : Fin r → ℕ) (a : ℕ) (e : Fin m → Fin r) : Decidable (test y a e) := by
  unfold test; infer_instance

theorem test_iff (y : Fin r → ℕ) (a : ℕ) (e : Fin m → Fin r) :
    test y a e ↔ AtLevel y a e :=
  ⟨fun h => ⟨fun _ _ u => h.1 _ _ u,h.2.1,h.2.2⟩,
   fun h => ⟨fun _ _ u => h.inj u,h.here,h.onto⟩⟩

instance good_dec : Decidable q.Good :=
  decidable_of_iff (test q.level 0 q.left ∧ test q.level k q.right)
    (and_congr (test_iff ..) (test_iff ..))

def readout (x : Input r) : Pair m n :=
  ((q.up x ^ k).submatrix q.left q.right,(q.down x ^ k).submatrix q.right q.left)

def balance (A : Mat m m) (B : Mat n n) (x : Input r) :=
  q.up x * q.down x + supported q.right B = q.down x * q.up x + supported q.left A

def realize (h : q.Good) (x : Input r) (e : q.balance A B x) : Diagram (Fin r) A B k where
  level := q.level
  bound i := Nat.le_of_lt_succ (q.height i).isLt
  left := q.left
  right := q.right
  lo := h.1
  hi := h.2
  R := q.up x
  S := q.down x
  up := q.right_grade x
  down := q.left_grade x
  balance := e

theorem sound (h : q.Good) (x : Input r) (e : q.balance A B x) (hk : 0 < k) :
    Products A B k (q.readout x).1 (q.readout x).2 := by
  have p := (q.realize h x e).products hk
  rw [Diagram.front,Diagram.rear,select,select] at p
  exact p
end Pattern

end WilliamsSSE.Paper.Strip
