import Paper.LowTripleCounts

/-! # Minimum-label counts including ties -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}
variable {r s : ℕ}

def fork (x y z : Fin r) := yes (x < y ∧ x < z)
def weakFork (x y z : Fin r) := yes (x ≤ y ∧ x ≤ z)
def weakRise (x y z : Fin r) := yes (x ≤ y ∧ y ≤ z)
def mixedRise (x y z : Fin r) := yes (x ≤ y ∧ y < z)

theorem fork_eq (x y z : Fin r) :
    fork x y z = rise x y z + rise x z y + sameHigh x y z := by
  unfold fork rise sameHigh
  rw [← yes_or (by omega),← yes_or (by omega)]
  exact congrArg yes (propext (by omega))

theorem mixed_eq (x y z : Fin r) :
    mixedRise x y z = rise x y z + sameLow x y z := by
  unfold mixedRise rise sameLow
  rw [← yes_or (by omega)]
  exact congrArg yes (propext (by omega))

theorem weak_eq (x y z : Fin r) :
    weakRise x y z = mixedRise x y z + sameHigh x y z + sameAll x y z := by
  unfold weakRise mixedRise sameHigh sameAll
  rw [← yes_or (by omega),← yes_or (by omega)]
  exact congrArg yes (propext (by omega))

theorem pivot_eq (x y z : Fin r) :
    weakFork x y z = weakRise x y z + mixedRise x z y := by
  unfold weakFork weakRise mixedRise
  rw [← yes_or (by omega)]
  exact congrArg yes (propext (by omega))

theorem fork_count (r : ℕ) : tri (fork (r:=r)) = 2 * triple r + chooseTwo r := by
  rw [tri_eq fork_eq,tri_plus,tri_plus,tri_yz rise,high_count,two_mul]
  rfl

theorem mixed_count (r : ℕ) : tri (mixedRise (r:=r)) = triple r + chooseTwo r := by
  rw [tri_eq mixed_eq,tri_plus,low_count]
  rfl

theorem weak_count (r : ℕ) : tri (weakRise (r:=r)) = triple r + 2*chooseTwo r + r := by
  rw [tri_eq weak_eq,tri_plus,tri_plus,high_count,all_count,mixed_count]
  ring

theorem pivot_count (r : ℕ) : tri (weakFork (r:=r)) = 2*triple r + 3*chooseTwo r + r := by
  rw [tri_eq pivot_eq,tri_plus,tri_yz mixedRise,mixed_count,weak_count]
  ring

end WilliamsSSE.Paper.LowPeriods
end
