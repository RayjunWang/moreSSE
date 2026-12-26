import Paper.LowTail

/-! # Collapsing constant-vertex contributions into row and column tails -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}
open Williams.StationaryTriangles
variable {R R' : Rect m n} {S S' : Rect n m}
variable {i j u : Fin m} {k l t : Fin n}

def colTail (R : Rect m n) (S : Rect n m) (i : Fin m) (k : Fin n) :=
  above (fun u => mass R S u k) i
def rowTail (R : Rect m n) (S : Rect n m) (i : Fin m) (k : Fin n) :=
  above (mass R S i) k

def rowPart (R : Rect m n) (S : Rect n m) (i : Fin m) (k : Fin n) :=
  mass R S i k * (colTail R S i k)^2 + chooseTwo (mass R S i k+1)*colTail R S i k

def colPart (R : Rect m n) (S : Rect n m) (i : Fin m) (k : Fin n) :=
  chooseTwo (mass R S i k)*rowTail R S i k

theorem row_sum (R : Rect m n) (S : Rect n m) (i : Fin m) (k : Fin n) :
    (∑ j, ∑ u, rowTerm R S i j u k) = rowPart R S i k := by
  simp only [rowTerm,rowPart,colTail,above,sum_add_distrib,← mul_sum,sum_equal]
  apply congrArg₂ (· + ·)
  · rw [sq,← mul_assoc]
    simp only [mul_sum]
    simp only [sum_mul]
    apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro u _
    rw [yes_and]
    ring
  rw [mul_sum]
  apply sum_congr rfl;intro u _
  ring

theorem col_sum (R : Rect m n) (S : Rect n m) (i : Fin m) (k : Fin n) :
    (∑ l, ∑ t, colTerm R S i k l t) = colPart R S i k := by
  simp only [colTerm,colPart,rowTail,above,sum_equal,mul_sum]
  apply sum_congr rfl;intro l _
  ring

theorem sum_flat [Fintype A] (i : A) (a : ℤ) :
    (∑ j, ∑ u, yes (Flat i j u) * a) = a := by
  simp only [Flat,yes_and,mul_assoc,← mul_sum,sum_equal]

end WilliamsSSE.Paper.LowPeriods
end
