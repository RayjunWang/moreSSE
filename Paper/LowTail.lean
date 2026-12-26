import Paper.LowBlocks

/-! # Factoring triangular tails in a triple sum -/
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

theorem outer_last [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℤ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def above (f : Fin n → ℤ) (k : Fin n) := ∑ t, yes (k < t) * f t
def fromHere (f : Fin n → ℤ) (k : Fin n) := ∑ t, yes (k ≤ t) * f t

theorem expand_left (f g h : Fin n → ℤ) :
    (∑ k, ∑ l, ∑ t, yes (Leads t k l) * (f k * g l * h t)) =
    ∑ t, fromHere f t * above g t * h t := by
  rw [outer_last]
  simp only [fromHere,above,sum_mul]
  simp only [mul_sum]
  simp only [sum_mul]
  apply sum_congr rfl;intro t _
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro l _
  rw [Leads,yes_and]
  ring

theorem expand_right (f g h : Fin n → ℤ) :
    (∑ k, ∑ l, ∑ t, yes (Leads l t k) * (f k * g l * h t)) =
    ∑ l, above f l * g l * fromHere h l := by
  conv_lhs => rw [sum_comm]
  simp only [fromHere,above,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl;intro l _
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro t _
  rw [Leads,yes_and]
  ring

def firstPart (R : Rect m n) (S : Rect n m) (i j u : Fin m) (k : Fin n) :=
  yes (Leads i j u) *
    (fromHere (face R S i j) k * above (face R S j u) k * face R S u i k -
      above (face R S i j) k * face R S j u k * fromHere (face R S u i) k)

theorem free_sum (R : Rect m n) (S : Rect n m) (i j u : Fin m) :
    (∑ k, ∑ l, ∑ t, freeTerm R S i j u k l t) = ∑ k, firstPart R S i j u k := by
  simp only [freeTerm,firstPart,mul_assoc (yes (Leads i j u)),← mul_sum,sub_mul,
    sum_sub_distrib,expand_left,expand_right]

end WilliamsSSE.Paper.LowPeriods
end
