import Paper.LowPairs

/-! # The two order tests with distinct and with coincident vertices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}

variable {i j : Fin m} {k l : Fin n}
theorem invert_far (d : ¬(i=j ∧ k=l)) (a : Letters P Q i i k) (b : Letters P Q j j l) :
    invert (arc P Q i i k a) (arc P Q j j l b) = yes (i<j ∧ l<k) := by
  unfold invert
  apply congrArg yes
  apply propext
  simp only [tag,other,arc,token,Prod.Lex.toLex_lt_toLex]
  omega

theorem turn_far (d : ¬(i=j ∧ k=l)) (a : Letters P Q i j k) (b : Letters P Q j i l) :
    turn (arc P Q i j k a) (arc P Q j i l b) = yes (i<j ∧ l≤k) := by
  unfold turn
  apply congrArg yes
  apply propext
  simp only [tag,other,arc,token,Prod.Lex.toLex_lt_toLex]
  omega

theorem invert_near (a b : Letters P Q i i k) :
    invert (arc P Q i i k a) (arc P Q i i k b) = yes (a.1<b.1)*yes (b.2<a.2) := by
  rw [invert,← yes_and]
  apply congrArg yes
  apply propext
  simp only [tag,other,arc,token,Prod.Lex.toLex_lt_toLex,lt_self_iff_false,false_or,true_and]
  omega

theorem turn_near (a b : Letters P Q i i k) :
    turn (arc P Q i i k a) (arc P Q i i k b) = yes (a.1<b.1)*yes (b.2≤a.2) := by
  rw [turn,← yes_and]
  apply congrArg yes
  apply propext
  simp only [tag,other,arc,token,Prod.Lex.toLex_lt_toLex,lt_self_iff_false,false_or,true_and]
  omega

theorem inv_diagonal (P : Mat m n) (Q : Mat n m) (i : Fin m) (k : Fin n) :
    invAt P Q i i k k = chooseTwo (P i k)*chooseTwo (Q k i) := by
  simp only [invAt,invert_near]
  rw [pair_split (fun x y : Fin (P i k) => yes (x<y)) (fun x y : Fin (Q k i) => yes (y<x))]
  have t : (∑ x : Fin (Q k i), ∑ y, yes (y<x)) = ∑ x : Fin (Q k i), ∑ y, yes (x<y) := sum_comm
  rw [t,count_less,count_less,Fintype.card_fin,Fintype.card_fin]

theorem turn_diagonal (P : Mat m n) (Q : Mat n m) (i : Fin m) (k : Fin n) :
    turnAt P Q i i k k = chooseTwo (P i k)*chooseTwo (Q k i+1 : ℤ) := by
  simp only [turnAt,turn_near]
  rw [pair_split (fun x y : Fin (P i k) => yes (x<y)) (fun x y : Fin (Q k i) => yes (y≤x))]
  have t : (∑ x : Fin (Q k i), ∑ y, yes (y≤x)) = ∑ x : Fin (Q k i), ∑ y, yes (x≤y) := sum_comm
  rw [t,count_less,count_le,Fintype.card_fin,Fintype.card_fin]

theorem size (P : Mat m n) (Q : Mat n m) (i j : Fin m) (k : Fin n) :
    (Fintype.card (Letters P Q i j k) : ℤ) = (P i k:ℤ)*Q k j := by
  simp [Letters]

end WilliamsSSE.Paper.LowPeriods
end
