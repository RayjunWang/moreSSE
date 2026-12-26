import Paper.NamedPossible

/-! # Computing the box, forward raise and new level for supplied columns -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]
open Decoration
variable {xs : List (Request m n)} {e : D B ≃ₗ[ℤ] D A}
open Williams.LagSearch (Box value normal_pair limit anyYes any_iff)

def budget (X : ZMat m n) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => (X i j).natAbs

theorem budget_ok (X : ZMat m n) : Pivot.Small (budget X) X := by
  intro i j
  apply le_trans _ Nat.lt_two_pow_self.le
  exact le_trans (Finset.le_sup (f:=fun j => (X i j).natAbs) (Finset.mem_univ j))
    (Finset.le_sup (f:=fun i => Finset.univ.sup fun j => (X i j).natAbs) (Finset.mem_univ i))

def frontBudget (A : Mat m m) (X : ZMat m n) := budget (ints A^m * X)
def middle (A : Mat m m) (B : Mat n n) (X : ZMat m n) :=
  PosLag.frontBits n (budget (ints B)) (frontBudget A X)
def boxSize (A : Mat m m) (B : Mat n n) (X : ZMat m n) :=
  PosLag.length m n (budget (ints A)) (budget (ints B)) (middle A B X)
def extra (A : Mat m m) (B : Mat n n) (X : ZMat m n) :=
  PosLag.forward m n (budget (ints A)) (middle A B X)
def raised (A : Mat m m) (B : Mat n n) (X : ZMat m n) :=
  boxSize A B X + (extra A B X + m)

theorem forward_exists (o : Ordered e) (h : Describes e.toLinearMap X c) :
    ∃ (x : Box (limit A B (boxSize A B X))) (y : Box (limit B A (boxSize A B X))),
      ints (value x)=ints A^raised A B X * X ∧
      Lag A B (value x) (value y) (boxSize A B X + (boxSize A B X + boxSize A B X)) := by
  have w : PosLag.At A B (ints A^m*X) (extra A B X) (boxSize A B X) :=
    PosLag.designated (budget_ok _) (budget_ok _)
      (PosLag.front_small (budget_ok _) (budget_ok _)) (possible o h)
  obtain ⟨U,V,p,g⟩ := w
  obtain ⟨x,y,a,b⟩ := normal_pair p le_rfl
  refine ⟨x,y,?_,b⟩
  rw [a,ints_mul,ints_pow,g,← signed_power (advance h),raised,pow_add,pow_add,
    Matrix.mul_assoc,Matrix.mul_assoc]

end WilliamsSSE.Paper.Named
end
