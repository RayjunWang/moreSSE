import Paper.NamedBounds

/-! # Decision with a signed matrix of generator images at a common level -/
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

def columns (A : Mat m m) (B : Mat n n) (X : ZMat m n)
    (c : ℕ) (xs : List (Request m n)) : Bool :=
  let k := boxSize A B X
  let q := raised A B X
  anyYes fun x : Box (limit A B k) =>
    anyYes fun y : Box (limit B A k) =>
      decide (ints (value x)=ints A^q * X) &&
      specified A B (value x) (value y) (k+(k+k)) (c+q) xs

theorem decide_columns (a : PrimitiveGraph A) (b : PrimitiveGraph B)
    (g : ¬ (m=1 ∧ A=1)) :
    columns A B X c xs=true ↔
      ∃ e : D B ≃ₗ[ℤ] D A, Ordered e ∧ Generators e X c ∧ Realizes e xs := by
  simp only [columns,any_iff,Bool.and_eq_true,decide_eq_true_eq,decide_given a b g]
  constructor
  · rintro ⟨x,y,h,_,e,o,w,r⟩
    exact ⟨e,o,(generators_iff o).mpr (pull_back w h),r⟩
  rintro ⟨e,o,h,r⟩
  have w := (generators_iff o).mp h
  obtain ⟨x,y,p,z⟩ := forward_exists o w
  refine ⟨x,y,p,z,e,o,?_,r⟩
  change Describes e.toLinearMap (ints (value x)) _
  rw [p]
  exact w.raise _

end WilliamsSSE.Paper.Named
end
