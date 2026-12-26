import Paper.LowMixed

/-! # Pairing cyclically shifted half-edge labels without independence assumptions -/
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

theorem letters_lt (r s : ℕ) :
    (∑ x : Fin r × Fin s, ∑ y : Fin r × Fin s, yes (LTpair x.1 y.1 x.2 y.2)) =
      chooseTwo ((r:ℤ)*s) := by
  have e := relabel (@toLex (Fin r × Fin s)) (fun x y => yes (x < y))
  rw [count_less,Fintype.card_lex,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul] at e
  simpa only [Prod.Lex.toLex_lt_toLex] using e

theorem letters_le (r s : ℕ) :
    (∑ x : Fin r × Fin s, ∑ y : Fin r × Fin s, yes (LEpair x.1 y.1 x.2 y.2)) =
      chooseTwo ((r:ℤ)*s+1) := by
  have e := relabel (@toLex (Fin r × Fin s)) (fun x y => yes (x ≤ y))
  rw [count_le,Fintype.card_lex,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul] at e
  simpa only [Prod.Lex.toLex_le_toLex] using e

def crossLabels (A B C D : Type) :
    (A × B) × (A × C) × (D × B) ≃ (B × A) × (B × A) × (D × C) where
  toFun x := ((x.2.2.2,x.1.1),(x.1.2,x.2.1.1),(x.2.2.1,x.2.1.2))
  invFun x := ((x.1.2,x.2.1.1),(x.2.1.2,x.2.2.2),(x.2.2.1,x.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

theorem cross_sum {D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : B × A → B × A → ℤ) :
    (∑ a : A × B, ∑ b : A × C, ∑ c : D × B, f (c.2,a.1) (a.2,b.1)) =
    (Fintype.card (D × C) : ℤ) * ∑ x, ∑ y, f x y := by
  have e := Equiv.sum_comp (crossLabels A B C D) (fun x => f x.1 x.2.1)
  simp only [Fintype.sum_prod_type,crossLabels,Equiv.coe_fn_mk] at e
  simp only [Fintype.sum_prod_type]
  rw [e]
  simp only [sum_num,Fintype.card_prod,Nat.cast_mul,← mul_sum,mul_assoc]
  exact mul_left_comm _ _ _

theorem repeated_source (P : Mat m n) (Q : Mat n m) (i : Fin m) (d : k < l) :
    moveAt P Q i i i k l k =
    chooseTwo ((P i k : ℤ)*Q k i) * ((P i l : ℤ)*Q l i) := by
  simp only [moveAt,flat_source i d,sum_num,← mul_sum]
  rw [letters_lt,size,mul_comm]

theorem repeated_target (P : Mat m n) (Q : Mat n m) (k : Fin n) (d : i < u) :
    moveAt P Q i i u k k k =
    chooseTwo ((P i k : ℤ)*Q k i+1) * ((P u k : ℤ)*Q k u) := by
  simp only [moveAt,flat_target k d]
  rw [cross_sum (fun x y : Fin (Q k i) × Fin (P i k) => yes (LEpair x.1 y.1 x.2 y.2))]
  rw [letters_le,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
    mul_comm (Q k i : ℤ),mul_comm]

end WilliamsSSE.Paper.LowPeriods
end
