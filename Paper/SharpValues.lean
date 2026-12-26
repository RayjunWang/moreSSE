import Paper.SharpCommon

/-! # The modulus at a prime index -/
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

theorem prime_period {p : ℕ} (hp : Nat.Prime p) : period p = p^2 := by
  have l := Nat.log_pow hp.one_lt 1
  rw [pow_one] at l
  rw [period,hp.primeFactors,prod_singleton,l,hp.factorization_self]

theorem two : period 2 = 4 := prime_period Nat.prime_two
theorem three : period 3 = 9 := prime_period Nat.prime_three

end WilliamsSSE.Paper.Sharp
end
