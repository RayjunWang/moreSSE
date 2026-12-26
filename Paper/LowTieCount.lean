import Paper.LowTieTest

/-! # An integral count for the two constant vertex triples -/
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

theorem plus_count (r s : ℕ) :
    tri (plusTie (r:=r) (s:=s)) =
      chooseTwo r * (triple s + 2*chooseTwo s + s) +
      (2*triple r + chooseTwo r) * (2*triple s + 3*chooseTwo s + s) := by
  rw [tri_eq plus_eq,tri_plus,tri_pair,tri_pair,tri_zxy weakRise,tri_zxy weakFork,
    weak_count,pivot_count,low_count,fork_count]

theorem minus_count (r s : ℕ) :
    tri (minusTie (r:=r) (s:=s)) =
      chooseTwo r * (triple s + chooseTwo s) +
      (2*triple r + chooseTwo r) * (2*triple s + chooseTwo s) +
      triple r * chooseTwo s := by
  rw [tri_eq minus_eq,tri_plus,tri_plus,tri_pair,tri_pair,tri_pair,tri_yz sameLow,
    tri_xy mixedRise,tri_xy fork,tri_yz rise,tri_xy sameLow,low_count,low_count,
    mixed_count,fork_count,fork_count]
  rfl

def cubeDiv (x : ℤ) := (x^3-x)/3

theorem cubeDiv_nat (r : ℕ) : cubeDiv r = 2*(triple r+chooseTwo r) := by
  unfold cubeDiv
  rw [← triple_equation]
  omega

theorem constant_count (r s : ℕ) :
    tri (fun p q t : Fin r × Fin s => plusTie p q t - minusTie p q t) =
    s*cubeDiv r + 3*((triple r+chooseTwo r)*chooseTwo s) := by
  rw [tri_minus,plus_count,minus_count,cubeDiv_nat]
  ring

theorem move_const (P : Mat m n) (Q : Mat n m) (i : Fin m) (k : Fin n)
    (a b c : Letters P Q i i k) :
    move (arc P Q i i k a) (arc P Q i i k b) (arc P Q i i k c) =
    plusTie a b c - minusTie a b c := by
  simp only [move,first3,next3,tag,other,arc,token,Prod.Lex.toLex_lt_toLex,
    Prod.Lex.toLex_le_toLex,lt_self_iff_false,false_or,true_and,← Fin.lt_def,← Fin.le_def,
    Fin.val_inj]
  rfl

theorem move_const_total (P : Mat m n) (Q : Mat n m) (i : Fin m) (k : Fin n) :
    (moveAt P Q i i i k k k : Fin 3) =
    (((Q k i : ℤ)*cubeDiv (P i k) : ℤ) : Fin 3) := by
  have e : moveAt P Q i i i k k k =
      tri (fun a b c : Letters P Q i i k => plusTie a b c - minusTie a b c) :=
    tri_eq (move_const P Q i k)
  rw [e,constant_count,Int.cast_add,Int.cast_mul (3:ℤ),show ((3:ℤ):Fin 3)=0 by decide,
    zero_mul,add_zero]

end WilliamsSSE.Paper.LowPeriods
end
