import Paper.SharpGrid

/-! # Using both rectangles as the coordinates of a single signed input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sharp
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open WilliamsSSE.LocalTest WilliamsSSE.Differences Williams.StationaryTriangles
open LowPeriods
variable {j L h k : ℕ}

abbrev Slot (m n : ℕ) := (Fin m × Fin n) ⊕ (Fin n × Fin m)

def inputs (R : Rect m n) (S : Rect n m) : Slot m n → ℤ :=
  Sum.elim (fun i => R i.1 i.2) (fun i => S i.1 i.2)

def left (v : Slot m n → ℕ) : Mat m n := Matrix.of fun i t => v (.inl (i,t))
def right (v : Slot m n → ℕ) : Mat n m := Matrix.of fun t i => v (.inr (t,i))

def sample (j : ℕ) (v : Slot m n → ℕ) := coordinate j (left v) (right v)

theorem left_change (v : Slot m n → ℕ) (i : Fin m × Fin n) (z : ℕ) :
    left (Function.update v (.inl i) z) = vary (left v) i z ∧
    right (Function.update v (.inl i) z) = right v := by
  constructor <;> ext <;> simp [left,right,vary,Function.update_apply]

theorem right_change (v : Slot m n → ℕ) (i : Fin n × Fin m) (z : ℕ) :
    left (Function.update v (.inr i) z) = left v ∧
    right (Function.update v (.inr i) z) = vary (right v) i z := by
  constructor <;> ext <;> simp [left,right,vary,Function.update_apply]

theorem sample_degree (j m n : ℕ) : Separate j (sample (m:=m) (n:=n) j) := by
  intro v i
  cases i with
  | inl i =>
    have e (z : ℕ) : sample j (Function.update v (.inl i) z) =
        coordinate j (vary (left v) i z) (right v) := by
      rw [sample,(left_change v i z).1,(left_change v i z).2]
    simp only [e]
    exact (separate_degree j).first _ _ _
  | inr i =>
    have e (z : ℕ) : sample j (Function.update v (.inr i) z) =
        coordinate j (left v) (vary (right v) i z) := by
      rw [sample,(right_change v i z).1,(right_change v i z).2]
    simp only [e]
    exact (separate_degree j).last _ _ _

theorem interpolate_natural (j : ℕ) (P : Mat m n) (Q : Mat n m) :
    evaluate j (sample j) (inputs (ints P) (ints Q)) = coordinate j P Q := by
  let v : Slot m n → ℕ := Sum.elim (fun i => P i.1 i.2) (fun i => Q i.1 i.2)
  have e : inputs (ints P) (ints Q) = fun i => (v i : ℤ) := by
    funext i
    cases i <;> rfl
  rw [e,at_natural (sample_degree _ _ _)]
  rfl

end WilliamsSSE.Paper.Sharp
end
