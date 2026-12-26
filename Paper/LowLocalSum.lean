import Paper.LowLocal

/-! # Reindexing the sign and rotation contributions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}

def invAt (P : Mat m n) (Q : Mat n m) (i j : Fin m) (k l : Fin n) : ℤ :=
  ∑ a, ∑ b, invert (arc P Q i i k a) (arc P Q j j l b)

def turnAt (P : Mat m n) (Q : Mat n m) (i j : Fin m) (k l : Fin n) : ℤ :=
  ∑ a, ∑ b, turn (arc P Q i j k a) (arc P Q j i l b)

def moveAt (P : Mat m n) (Q : Mat n m) (i j u : Fin m) (k l t : Fin n) : ℤ :=
  ∑ a, ∑ b, ∑ c, move (arc P Q i j k a) (arc P Q j u l b) (arc P Q u i t c)

theorem fixed_sum (P : Mat m n) (Q : Mat n m) :
    (∑ x : Track 1 P Q, ∑ y : Track 1 P Q, Orders.parity (1:Fin 2) x y) =
    ((∑ i, ∑ j, ∑ k, ∑ l, invAt P Q i j k l : ℤ) : Fin 2) := by
  rw [sum_one _ (fun x h => by simp [Orders.parity,h])]
  simp only [Int.cast_sum,invAt]
  apply sum_congr rfl; intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro k _
  have sw {Y Z V : Type} [Fintype Y] [Fintype Z] [Fintype V] (f : Y → Z → V → Fin 2) :
      (∑ y, ∑ z, ∑ v, f y z v) = ∑ v, ∑ y, ∑ z, f y z v := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [sw (Y:=Fin m) (Z:=Fin n) (V:=Letters P Q i i k)]
  apply sum_congr rfl; intro a _
  rw [sum_one _ (fun y h => by simp [Orders.parity,h])]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro l _
  exact sum_congr rfl fun b _ => count_fixed rfl rfl

theorem second_sum (P : Mat m n) (Q : Mat n m) :
    atLevel 1 ((SG.rule 2).cost (ints P) (ints Q)) =
    ((∑ i, ∑ j, ∑ k, ∑ l, (invAt P Q i j k l + turnAt P Q i j k l) : ℤ) : Fin 2) := by
  rw [second,fixed_sum,sum_two (P:=P) (Q:=Q) (charge (fun i => -i)) (fun _ h => if_neg h)]
  simp only [sum_add_distrib,Int.cast_add,Int.cast_sum,turnAt]
  refine congrArg₂ (· + ·) rfl ?_
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro a _
  exact sum_congr rfl fun b _ => count_two _ _ rfl rfl

theorem third_sum (P : Mat m n) (Q : Mat n m) :
    atLevel 2 ((SG.rule 3).cost (ints P) (ints Q)) =
    ((∑ i, ∑ j, ∑ u, ∑ k, ∑ l, ∑ t, moveAt P Q i j u k l t : ℤ) : Fin 3) := by
  rw [third,sum_three (P:=P) (Q:=Q) (charge (fun i => -i)) (fun _ h => if_neg h)]
  simp only [Int.cast_sum,moveAt]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  exact sum_congr rfl fun c _ => count_three _ _ _ rfl rfl rfl

end WilliamsSSE.Paper.LowPeriods
end
