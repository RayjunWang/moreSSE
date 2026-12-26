import Paper.RowTrace
import Paper.RowImageBasis

/-! # The actual intermediate bases and measured steps -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {P : Rect m n} {Q : Rect n k}
variable {X : Rect m m} {Y : Rect n n} {r : ℕ}

variable {T : Type} {g : Gauge l T} {A : Rect k k} {U : Rect n k} {log : List (ℕ × T)}

/-- A signed word in the bases of the successive saturated images.
At each stage the columns are in the original coordinates. The first
rectangle is the inclusion and the second is the action of X. -/
inductive History {l : ℕ} {T : Type} (g : Gauge l T) {m k : ℕ}
    (X : Rect m m) (A : Rect k k) :
    ∀ {n : ℕ}, ℕ → Rect m n → Rect n n → Rect n k → List (ℕ × T) → Prop
  | one {r : ℕ} (P : Rect m k) (R S : Rect k k) {t : T} :
      R = 1 → Image X r P → Image X (r+1) (P*R) → X*P = (P*R)*S → g.reads R S t →
      A = S*R → History g X A r P (R*S) R [(k,t)]
  | cons {n j r : ℕ} (P : Rect m n) (R : Rect n j) (S : Rect j n)
      {U : Rect j k} {t : T} {log : List (ℕ × T)} :
      Image X r P → X*P = (P*R)*S → g.reads R S t →
      History g X A (r+1) (P*R) (S*R) U log →
      History g X A r P (R*S) (R*U) ((n,t)::log)

theorem Trace.history_from (w : Trace g A Y U log) (z : Frame X r P Y) :
    History g X A r P Y U log := by
  induction w generalizing r with
  | one R S one a b e =>
    exact .one P R S one z.basis (z.next a).basis (z.square.trans (Matrix.mul_assoc P R S).symm) b e
  | cons R S a b _ ih =>
    exact .cons P R S z.basis (z.square.trans (Matrix.mul_assoc P R S).symm) b (ih (z.next a))

theorem Trace.history (w : Trace g A Y U log) : History g Y A 0 1 Y U log :=
  w.history_from (initial Y)

theorem History.lastBasis (w : History g X A r P Y U log) :
    Image X (r+log.length) (P*U) := by
  induction w with
  | one _ _ _ _ _ a _ _ _ => exact a
  | cons P R S _ _ _ _ ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm,← Matrix.mul_assoc]
    exact ih

theorem Trace.lastBasis (w : Trace g A Y U log) : Image Y log.length U := by
  simpa using w.history.lastBasis

end WilliamsSSE.Paper.RowTest
end
