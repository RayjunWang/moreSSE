import Paper.DelayStable

/-! # A finite search range for a prescribed delay -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Delay
open Finset Matrix Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m n r k a b d j l : ℕ} {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m} {R : Matrix (Fin m) (Fin n) ℤ}


def mag (T : Z n m) : Mat n m := of fun i j => (T i j).natAbs

theorem estimate {T : Z n m} {δ : ℤ} {X : Mat m n}
    (h : δ ≠ 0) (u : T * ints P = δ • ints B) (v : Ge X P) :
    Ge (mag T * X) B := by
  intro i j
  have z := congrArg (fun C => C i j) u
  change (T*ints P) i j = (δ • ints B) i j at z
  have e : B i j ≤ ((T * ints P) i j).natAbs := by
    rw [z,Matrix.smul_apply,smul_eq_mul,ints_apply,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr h)
  apply e.trans
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply (Int.natAbs_sum_le ..).trans
  apply sum_le_sum
  intro x _
  rw [Int.natAbs_mul,ints_apply,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (v x j)

def inverse (B : Mat n n) (R : Z m n) :=
  (ints B)^n * (inner (stationary R B)).num

def bound (A : Mat m m) (B : Mat n n) (R : Z m n) (k : ℕ) :=
  mag (inverse B R) * LagSearch.limit A B k

def period (n : ℕ) := (range n).lcm Nat.succ

theorem period_pos (n : ℕ) : 0 < period n := by
  apply Nat.pos_of_ne_zero
  simp [period,Finset.lcm_eq_zero_iff]

theorem period_big (s : ℕ) (h : 0 < s) (v : s ≤ n) : s ∣ period n := by
  cases s with
  | zero => omega
  | succ s => exact dvd_lcm (f:=Nat.succ) (mem_range.mpr v)

theorem maximum (w : At A B R k a P Q) (u : n ≤ a) :
    Ge (bound A B R k) (B^(a+k)) :=
  estimate (inner_inverse (stationary R B)).1
    (w.evaluate u (w.inverse (inner_inverse _).2)) w.small

theorem mass_bound (w : At A B R k a P Q) (u : n ≤ a) :
    mass (B^(a+k)) ≤ mass (bound A B R k) :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => maximum w u i j

def cutoff (A : Mat m m) (B : Mat n n) (R : Z m n) (k : ℕ) :=
  n + period n * (1 + mass (bound A B R k))

theorem below (w : At A B R k a P Q) (p : Early B a) :
    a < cutoff A B R k := by
  by_cases u : n ≤ a
  · exact p.bound (period_pos n) period_big (mass_bound w u)
  unfold cutoff
  omega

end WilliamsSSE.Paper.Words.Delay
