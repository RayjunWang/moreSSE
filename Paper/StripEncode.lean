import Paper.StripFamilies
import Paper.StripNumber

/-! # Reading a template and its multiplicities from a diagram -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Strip
open LinearSets Matrix Finset WilliamsSSE.Paper.Words
open WilliamsSSE.Signed (Mat)
variable {I M : Type} [AddCommMonoid M] {f : I → Prop}
  {X Y : Rect I I} {m n r k c : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

noncomputable section
open scoped Classical

namespace Limited
variable {D : Diagram (Fin r) A B k} (u : Limited D c)

def edge (D : Diagram (Fin r) A B k) (b : Bool) := if b then D.R else D.S

def frame : Pattern m n k c r where
  height i := ⟨_,Nat.lt_succ_of_le (D.bound i)⟩
  left := D.left
  right := D.right
  color i := decide (u.flag i)
  entry b i j := ⟨min (edge D b i j) c,Nat.lt_succ_of_le (min_le_right _ _)⟩

def data (D : Diagram (Fin r) A B k) : Input r := fun i => edge D i.1 i.2.1 i.2.2

theorem aligned : u.frame.Good := ⟨D.lo,D.hi⟩

theorem correct (b : Bool) : (u.frame.matrix b).eval (data D) = edge D b := by
  ext i j
  have step : 0 < edge D b i j → u.frame.grade b i j := by
    intro h
    cases b with
    | true =>
      have a := D.up (i:=i) (j:=j) h
      simpa [Pattern.grade,Pattern.level,frame] using a
    | false =>
      have a := D.down (i:=i) (j:=j) h
      simpa [Pattern.grade,Pattern.level,frame] using a
  have ord : 0 < edge D b i j → u.flag i → u.flag j := by
    cases b
    · exact fun h x => u.down h x
    · exact fun h x => u.up h x
  have small : ¬ Cross u.flag i j → edge D b i j ≤ c := by
    intro h
    cases b
    · exact (u.fixed i j h).2
    · exact (u.fixed i j h).1
  rw [Pattern.eval_matrix]
  by_cases x : edge D b i j = 0
  · simp [Pattern.fixed,Pattern.moving,data,frame,x]
  have t := Nat.pos_of_ne_zero x
  simp only [Pattern.fixed,Pattern.moving,of_apply,step t,true_and]
  by_cases p : u.flag i
  · have q := ord t p
    have y := small fun e => e.1 p
    simp [frame,p,q,min_eq_left y]
  by_cases q : u.flag j
  · simp [frame,p,q,data]
  have y := small fun e => q e.2
  simp [frame,p,q,min_eq_left y]

theorem read_up : u.frame.up (data D) = D.R := u.correct true
theorem read_down : u.frame.down (data D) = D.S := u.correct false

theorem balance : u.frame.balance A B (data D) := by
  rw [Pattern.balance,u.read_up,u.read_down]
  exact D.balance

theorem readout : u.frame.readout (data D) = (D.front,D.rear) := by
  rw [Pattern.readout,u.read_up,u.read_down,Diagram.front,Diagram.rear,select,select]
  rfl

theorem captures : Member (u.frame.families A B) (D.front,D.rear) :=
  u.frame.families_iff.mpr ⟨u.aligned,data D,u.balance,u.readout⟩

end Limited
end

end WilliamsSSE.Paper.Strip
