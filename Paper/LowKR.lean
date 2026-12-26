import Paper.LowComparison

/-! # The three Kim–Roush terms on nonnegative inputs -/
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

def termA (R : Rect m n) (S : Rect n m) (i j : Fin m) (k l : Fin n) :=
  yes (i<j ∧ l<k)*R i k*S k i*R j l*S l j

def termB (R : Rect m n) (S : Rect n m) (i j : Fin m) (k l : Fin n) :=
  yes (i<j ∧ l≤k)*R i k*S k j*R j l*S l i

def termC (R : Rect m n) (S : Rect n m) (i : Fin m) (k : Fin n) :=
  chooseTwo (R i k)*(S k i)^2

def krA (R : Rect m n) (S : Rect n m) := ∑ i, ∑ j, ∑ k, ∑ l, termA R S i j k l
def krB (R : Rect m n) (S : Rect n m) := ∑ i, ∑ j, ∑ k, ∑ l, termB R S i j k l
def krC (R : Rect m n) (S : Rect n m) := ∑ i, ∑ k, termC R S i k

def kr (R : Rect m n) (S : Rect n m) := krA R S + krB R S + krC R S

theorem entry (P : Mat m n) (i : Fin m) (k : Fin n) : ints P i k = (P i k : ℤ) := rfl

theorem kr_at (P : Mat m n) (Q : Mat n m) (i j : Fin m) (k l : Fin n) :
    invAt P Q i j k l + turnAt P Q i j k l =
      termA (ints P) (ints Q) i j k l + termB (ints P) (ints Q) i j k l +
      yes (i=j)*(yes (k=l)*termC (ints P) (ints Q) i k) := by
  unfold termA termB termC
  simp only [entry]
  by_cases d : i=j ∧ k=l
  · obtain ⟨rfl,rfl⟩ := d
    simp only [inv_diagonal,turn_diagonal,lt_self_iff_false,false_and,yes_false,yes_true,
      zero_mul,one_mul,zero_add,choose_step]
    linear_combination chooseTwo (P i k) * twice_choose (Q k i)
  have u : yes (i=j)*yes (k=l) = 0 := by rw [← yes_and,yes_not d]
  rw [← mul_assoc (yes (i=j)),u,zero_mul,add_zero]
  simp only [invAt,turnAt,invert_far d,turn_far d,sum_num,size]
  ring

theorem kr_natural (P : Mat m n) (Q : Mat n m) :
    atLevel 1 ((SG.rule 2).cost (ints P) (ints Q)) = (kr (ints P) (ints Q) : Fin 2) := by
  rw [second_sum,kr,krA,krB,krC]
  simp only [kr_at,sum_add_distrib,← mul_sum,sum_equal]

end WilliamsSSE.Paper.LowPeriods
end
