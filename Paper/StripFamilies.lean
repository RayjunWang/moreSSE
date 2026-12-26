import Paper.StripPattern
import Paper.LinearSolve

/-! # Running the finite linear solver on a template -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Strip
open LinearSets Matrix Finset WilliamsSSE.Paper.Words
open WilliamsSSE.Signed (Mat)
variable {I M : Type} [AddCommMonoid M] {f : I → Prop}
  {X Y : Rect I I} {m n r k c : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}


def finInc (e : Fin m → Fin r) : Mat m r :=
  of fun i j => if e i = j then 1 else 0

theorem finInc_eq (e : Fin m → Fin r) : finInc e = inc e := by
  ext i j
  by_cases h : e i = j <;> simp [finInc,inc,h]

def pins (e : Fin m → Fin r) (A : Mat m m) := (finInc e)ᵀ * A * finInc e

theorem pins_eq (e : Fin m → Fin r) (A : Mat m m) : pins e A = supported e A := by
  simp [pins,finInc_eq,supported]

def vectorize : Mat r r →+ (Fin r × Fin r → ℕ) where
  toFun X i := X i.1 i.2
  map_zero' := rfl
  map_add' _ _ := rfl

theorem vectorize_eq {X Y : Mat r r} : vectorize X = vectorize Y ↔ X = Y :=
  ⟨fun e => Matrix.ext fun i j => congrFun e (i,j),fun h => h ▸ rfl⟩

def block (e : Fin m → Fin r) (g : Fin n → Fin r) : Mat r r →+ Mat m n where
  toFun X := X.submatrix e g
  map_zero' := rfl
  map_add' _ _ := rfl

namespace Pattern
variable (q : Pattern m n k c r)

def equation (b : Bool) (E : Mat r r) :=
  ((((q.matrix b).mul (q.matrix (!b))).toForm.plus (.constant E)).post vectorize)

def out : Form (Input r) (Pair m n) :=
  (((q.matrix true).power k).toForm.post (block q.left q.right)).together
    (((q.matrix false).power k).toForm.post (block q.right q.left))

theorem out_eval (x : Input r) : q.out.eval x = q.readout x := by
  rw [out,Form.eval_together,Form.eval_post,Form.eval_post,Arrow.power_eval,Arrow.power_eval]
  rfl

theorem equates (x : Input r) :
    (q.equation true (pins q.right B)).eval x = (q.equation false (pins q.left A)).eval x ↔
    q.balance A B x := by
  simp only [equation,Form.eval_post,Form.eval_plus,Form.eval_constant,pins_eq,
    Arrow.mul_eval,vectorize_eq]
  rfl

def families (A : Mat m m) (B : Mat n n) : ListOf (Pair m n) :=
  if q.Good then
    solve (q.equation true (pins q.right B)) (q.equation false (pins q.left A)) q.out
  else ∅

theorem families_iff {z : Pair m n} :
    Member (q.families A B) z ↔ q.Good ∧ ∃ x, q.balance A B x ∧ q.readout x = z := by
  by_cases h : q.Good
  · rw [families,if_pos h,solve_iff]
    simp only [h,true_and,equates,out_eval]
  · simp [families,h,Member]

end Pattern

end WilliamsSSE.Paper.Strip
