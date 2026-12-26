import Paper.StackDecision

/-! # Reading low digits with a leading marker -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

def oddBit (x : ℕ) : Bool := decide (x%2 = 1)

theorem split (x : ℕ) : top (oddBit x) (x/2) = x := by
  unfold top oddBit
  by_cases p : x%2 = 1 <;> simp [p] <;> omega

theorem undo (b : Bool) (c : ℕ) :
    oddBit (top b c) = b ∧ top b c / 2 = c := by
  cases b <;> simp [top,oddBit]
  omega

def restore (c y : ℕ) : ℕ :=
  if c ≤ 1 then y else restore (c/2) (top (oddBit c) y)
termination_by c
decreasing_by omega

/-- After n pops of a nonempty input, c retains the popped digits in reverse,
and y is the part of x left on the first stack. -/
inductive Read (x : ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Read x 0 1 x
  | take {n c y : ℕ} (p : Read x n c y) (h : y ≠ 0) :
      Read x (n+1) (top (oddBit y) c) (y/2)

theorem Read.bounds (p : Read x n c y) : 2^n ≤ c ∧ c < 2^(n+1) := by
  induction p with
  | start => exact ⟨le_rfl,by decide⟩
  | @take n c y _ _ ih =>
    rw [pow_succ 2 (n+1),pow_succ 2 n]
    rw [pow_succ 2 n] at ih
    unfold top
    cases oddBit y <;> simp <;> omega

theorem Read.original (p : Read x n c y) : restore c y = x := by
  induction p with
  | start => rw [restore,if_pos le_rfl]
  | @take n c y v h ih =>
    have a : 0 < c := lt_of_lt_of_le (by positivity) v.bounds.1
    have e : ¬ top (oddBit y) c ≤ 1 := by unfold top; omega
    rw [restore,if_neg e,(undo ..).1,(undo ..).2,split]
    exact ih

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
