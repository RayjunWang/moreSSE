import Paper.TimeRemainder

/-! # Clearing one column with a fixed number of bounded updates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Matrix Finset
namespace ColumnBasis
variable {r m l k t j D : ℕ}
variable {C : Wide r m} {B : Pivot.Z r m} {p : Fin r} {v : Fin (r+m)}

def clear (D : ℕ) (C : Wide r m) (p : Fin r) (v : Fin (r+m)) : ℕ → Wide r m
  | 0 => C
  | k+1 => twice D (clear D C p v k) p v

theorem Live.clear (s : Live D p C) (e : p.val < v.val) (k : ℕ) :
    Live D p (clear D C p v k) := by
  induction k with
  | zero => exact s
  | succ k ih => exact (ih.tick e).tick e

theorem clear_span (s : Live D p C) (e : p.val < v.val) (k : ℕ) :
    lattice (clear D C p v k) = lattice C := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have t := s.clear e k
    rw [clear.eq_2,twice,tick_span (t.tick e) e,tick_span t e,ih]

theorem clear_other (D : ℕ) (C : Wide r m) {j : Fin (r+m)}
    (a : p.val < j.val) (b : j≠v) (i : Fin r) (k : ℕ) :
    clear D C p v k i j = C i j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clear.eq_2,twice,tick_other D _ a b,tick_other D _ a b,ih]

theorem shrinks (s : Live D p C) (e : p.val < v.val) (k : ℕ) :
    2^k * clear D C p v k p v ≤ (D:ℤ) := by
  induction k with
  | zero => simpa [clear] using (s.box p v).2
  | succ k ih =>
    rw [clear.eq_2,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (halves (s.clear e k) e) (by positivity)).trans ih

theorem clear_zero (s : Live D p C) (e : p.val < v.val) :
    clear D C p v D.size p v = 0 := by
  have t := shrinks s e D.size
  have b := ((s.clear e D.size).box p v).1
  by_contra h
  have q := le_mul_of_one_le_right (show 0 ≤ (2:ℤ)^D.size by positivity)
    (show 1 ≤ clear D C p v D.size p v by omega)
  have w : (D:ℤ) < 2^D.size := by exact_mod_cast Nat.lt_size_self D
  omega

end ColumnBasis

end WilliamsSSE.Paper.Fast
end
