import Paper.DetFactor

/-! # Materialized arrays for powers and coefficient lists -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegralDet
open Matrix Finset PowerSeries
variable {m n k j l t d N : ℕ}

def view {α : Type} (v : Vector α n) : Fin n → α := fun i => v[i]

theorem view_ofFn {α : Type} (f : Fin n → α) : view (Vector.ofFn f) = f := by
  funext i
  simp [view]

def keep {α : Type} (f : Fin n → α) : Fin n → α := view (Vector.ofFn f)

theorem keep_eq {α : Type} (f : Fin n → α) : keep f = f := view_ofFn f

abbrev Table (m n : ℕ) := Vector (Vector ℤ n) m

def store (A : Mat m n) : Table m n := Vector.ofFn fun i => Vector.ofFn (A i)

def read (v : Table m n) : Mat m n := of fun i j => v[i][j]

theorem read_store (A : Mat m n) : read (store A) = A := by
  ext i j
  simp [read,store]

def powerTable (A : Mat n n) : ℕ → Table n n
  | 0 => store 1
  | k+1 =>
    let V := powerTable A k
    store (read V * A)

def power (A : Mat n n) (k : ℕ) : Mat n n := read (powerTable A k)

theorem power_eq (A : Mat n n) (k : ℕ) : power A k = A^k := by
  unfold power
  induction k with
  | zero => rw [powerTable,read_store,pow_zero]
  | succ k ih => rw [powerTable,read_store,ih,pow_succ]

def item (A : Mat (n+1) (n+1)) : ℕ → ℤ
  | 0 => 1
  | 1 => -tip A
  | k+2 => -(rowBlock A * power (sectionMat A) k * colBlock A) 0 0

theorem item_eq (A : Mat (n+1) (n+1)) (k : ℕ) : item A k = coeff k (scalar A) := by
  rw [term_eq]
  match k with
  | 0 => rfl
  | 1 => rfl
  | k+2 => rw [item,power_eq,term]

end WilliamsSSE.Paper.IntegralDet
