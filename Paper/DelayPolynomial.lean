import Paper.DelayBits
import Paper.PeriodMod

/-! # Polynomial bit length of the least admissible delay -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Delay
open Finset Matrix Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m n r k a b d j l : ℕ} {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m} {R : Matrix (Fin m) (Fin n) ℤ}

open WilliamsSSE.Paper.Pivot (Small small_inverse inverseBits)
variable {t : ℕ}

/-- A polynomial in the dimensions, entry bit bound, and length itself. -/
def bits (m n t k : ℕ) := n+(n*n+(weightBits m n t k+1))+1

theorem period_le (n : ℕ) : period n ≤ 2^(n*n) := by
  have d : period n ∣ n.factorial := by
    apply Finset.lcm_dvd
    intro i hi
    exact Nat.dvd_factorial (Nat.succ_pos i) (mem_range.mp hi)
  exact (Nat.le_of_dvd (Nat.factorial_pos n) d).trans (Counting.factorial n)

theorem budget (m n t k : ℕ) :
    n + period n * (1+2^weightBits m n t k) ≤ 2^(bits m n t k) := by
  let s := weightBits m n t k
  have y : 1+2^s ≤ 2^(s+1) := by
    rw [pow_succ]
    have h : 0 < (2:ℕ)^s := by positivity
    omega
  have e := Nat.mul_le_mul (period_le n) y
  rw [← pow_add] at e
  have f : n ≤ 2^(n+(n*n+(s+1))) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have g := e.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ n))
  change n+period n * (1+2^s) ≤ 2^(n+(n*n+(s+1))+1)
  rw [pow_succ]
  omega

theorem first (h : Small t (ints A)) (g : Small t (ints B)) (v : Small t R)
    (p : Possible A B R k) : Nat.find p < 2^(bits m n t k) := by
  apply lt_of_lt_of_le _ (budget m n t k)
  obtain ⟨P,Q,w⟩ := Nat.find_spec p
  by_cases u : n ≤ Nat.find p
  · exact (minimal_early p).bound (period_pos n) period_big (weight h g v w u)
  omega

theorem polynomial (h : Small t (ints A)) (g : Small t (ints B)) (v : Small t R)
    (q : delay A B R k = some a) : a < 2^(bits m n t k) := by
  obtain ⟨e,j⟩ := delay_some.mp q
  let p : Possible A B R k := ⟨a,e⟩
  exact lt_of_le_of_lt (j _ (Nat.find_spec p)) (first h g v p)

theorem bounded_iff (h : Small t (ints A)) (g : Small t (ints B)) (v : Small t R) :
    Possible A B R k ↔ ∃ a : Fin (2^(bits m n t k)), Fits A B R k a := by
  exact ⟨fun p => ⟨⟨_,first h g v p⟩,Nat.find_spec p⟩,fun ⟨_,w⟩ => ⟨_,w⟩⟩

end WilliamsSSE.Paper.Words.Delay
