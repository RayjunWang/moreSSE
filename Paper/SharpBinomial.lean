import Paper.LowNine
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Vandermonde

/-! # Arithmetic of the entry modulus for a sign and gyration coordinate -/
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

def period (j : ℕ) :=
  ∏ p ∈ j.primeFactors, p^(j.factorization p + Nat.log p j)

def Sufficient (j L : ℕ) := ∀ u, 0 < u → u ≤ j → j ∣ L.choose u

theorem period_pos (j : ℕ) : 0 < period j :=
  prod_pos fun _ h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _

theorem mul_choose (L u : ℕ) (h : 0 < u) : L ∣ L.choose u * u := by
  cases u with
  | zero => omega
  | succ u =>
    cases L with
    | zero => simp
    | succ L =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_right _ _

theorem sufficient (j : ℕ) : Sufficient j (period j) := by
  intro u hu le
  have hj : j ≠ 0 := by omega
  by_cases h : (period j).choose u = 0
  · rw [h]; exact dvd_zero _
  rw [← Nat.factorization_prime_le_iff_dvd hj h]
  intro p hp
  by_cases d : p ∣ j
  · have m : p ∈ j.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,d,hj⟩
    have a : p^(j.factorization p + Nat.log p j) ∣ period j :=
      dvd_prod_of_mem (fun p => p^(j.factorization p + Nat.log p j)) m
    have b := (hp.pow_dvd_iff_le_factorization (mul_ne_zero h hu.ne')).mp
      (a.trans (mul_choose _ u hu))
    rw [Nat.factorization_mul h hu.ne',Finsupp.add_apply] at b
    have t := Nat.le_log_of_pow_le hp.one_lt
      ((Nat.le_of_dvd hu ((hp.pow_dvd_iff_le_factorization hu.ne').mpr le_rfl)).trans le)
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd d]
  exact Nat.zero_le _

theorem factorial_sufficient (j : ℕ) : Sufficient j (j*(2*j).factorial) := by
  intro u hu le
  have a := Nat.dvd_factorial hu (show u ≤ 2*j by omega)
  have d := (Nat.mul_dvd_mul_left j a).trans (mul_choose _ u hu)
  exact (Nat.mul_dvd_mul_iff_right hu).mp d

theorem choose_shift (a : Sufficient j L) (b : k ≤ j) (n : ℕ) :
    (L+n).choose k ≡ n.choose k [MOD j] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.cast_sum]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  intro i hi ne
  have h := a i (by omega) ((Nat.le_of_lt_succ (mem_range.mp hi)).trans b)
  rw [Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_mul]

end WilliamsSSE.Paper.Sharp
end
