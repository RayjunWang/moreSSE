import Paper.RowTrace

/-! # Checking each measurement and both products in a signed word -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
open scoped Fin.CommRing Fin.NatCast

variable {T : Type} {g : Gauge k T}

structure Reader (g : Gauge k T) where
  eval : ℕ → Rows → Rows → T
  sound : ∀ {m n : ℕ} {R S : Rows}, within n R = true → within m S = true →
    proper R = true → g.reads (matrix m n R) (matrix n m S) (eval m R S)

def krReader : Reader two where
  eval m R S := (first m R S,second m R S,third m R S)
  sound := by
    intro m n R S a _ c
    rw [first_eq a,second_eq a,third_eq a c]
    rfl

def cubeReader : Reader three where
  eval m R S := periodThree m R S % 3
  sound := by
    intro m n R S a b c
    rw [periodThree_eq a b c]
    rfl

def incRows (xs : List ℕ) : Rows := xs.map fun j => [(j,1)]

variable {A X Y R S U V : Rows} {log : List (ℕ × T)} {t : T}

theorem finish (d : Reader g) (R S : Rows)
    (a : (within n R && within n S && proper R) = true)
    (u : Regular (matrix n n R) (matrix n n S))
    (o : matchEntries (matrix n n R) 1 = true)
    (b : times S R = A) (c : d.eval n R S = t) :
    Trace g (matrix n n A) (matrix n n (times R S)) (matrix n n R) [(n,t)] := by
  simp only [Bool.and_eq_true] at a
  rw [times_valid a.1.1, ← c]
  exact .one _ _ (agree o) u (d.sound a.1.1 a.1.2 a.2) (product_eq a.1.2 b)

theorem attach (d : Reader g) (R S : Rows)
    (a : (within l R && within m S && proper R) = true)
    (u : Regular (matrix m l R) (matrix l m S))
    (b : times S R = Y) (c : times R V = U) (e : d.eval m R S = t)
    (w : Trace g (matrix n n A) (matrix l l Y) (matrix l n V) log) :
    Trace g (matrix n n A) (matrix m m (times R S)) (matrix m n U) ((m,t)::log) := by
  simp only [Bool.and_eq_true] at a
  rw [product_eq a.1.2 b] at w
  rw [times_valid a.1.1,product_eq a.1.1 c, ← e]
  exact .cons _ _ u (d.sound a.1.1 a.1.2 a.2) w

theorem start (a : times R S = X)
    (w : Trace g (matrix n n A) (matrix m m (times R S)) (matrix m n U) log) :
    Trace g (matrix n n A) (matrix m m X) (matrix m n U) log := a ▸ w

end WilliamsSSE.Paper.RowTest
end
