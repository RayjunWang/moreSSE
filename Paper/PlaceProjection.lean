import Paper.PlaceOrder

/-! # Choosing the positive sign gives a homomorphic retraction -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable [NeZero n]

def Adjust (x : group A false) (y : group A true) : Prop :=
  matrix y = matrix x ∨ matrix y = -matrix x

theorem exists_adjust (h : PrimitiveGraph A) (a : IsUnit (ints A)) (x : group A false) :
    ∃ y, Adjust x y := by
  have take (z : group A false) (w : Later A (matrix z)) :
      ∃ y : group A true, matrix y = matrix z :=
    ⟨⟨z.val, z.property.1,fun _ => ⟨w,ordered_inverse h a z w⟩⟩,rfl⟩
  rcases signed_cases h x with p|p
  · obtain ⟨y,u⟩ := take x p
    exact ⟨y,.inl u⟩
  · obtain ⟨y,u⟩ := take (negative A * x) (by rw [neg_mat]; exact p)
    exact ⟨y,.inr (u.trans (neg_mat _))⟩

omit [NeZero n] in
theorem Adjust.mul {x z : group A false} {y w : group A true}
    (a : Adjust x y) (b : Adjust z w) : Adjust (x*z) (y*w) := by
  simp only [Adjust,matrix_mul] at *
  rcases a with t|t <;> rcases b with u|u <;> simp [t,u]

theorem Adjust.unique (a : IsUnit (ints A)) {x : group A false} {y z : group A true}
    (b : Adjust x y) (c : Adjust x z) : y=z := by
  apply matrix_inj
  have w : matrix y ≠ -matrix z := by
    intro e
    apply ordered_sign a (y*z⁻¹)
    rw [matrix_mul,e,neg_mul,mul_inv]
  rcases b with t|t <;> rcases c with u|u <;> simp_all

def adjust (h : PrimitiveGraph A) (a : IsUnit (ints A)) : group A false →* group A true where
  toFun x := (exists_adjust h a x).choose
  map_one' := Adjust.unique a (exists_adjust h a 1).choose_spec (.inl rfl)
  map_mul' x y := Adjust.unique a (exists_adjust h a (x*y)).choose_spec
    (Adjust.mul (exists_adjust h a x).choose_spec (exists_adjust h a y).choose_spec)

theorem retract (h : PrimitiveGraph A) (a : IsUnit (ints A)) (y : group A true) :
    adjust h a (includeOrder A y) = y :=
  Adjust.unique a (exists_adjust h a (includeOrder A y)).choose_spec (.inl rfl)

theorem dichotomy (h : PrimitiveGraph A) (a : IsUnit (ints A)) (x : group A false) :
    x = includeOrder A (adjust h a x) ∨ x = negative A * includeOrder A (adjust h a x) := by
  have e : Adjust x (adjust h a x) := (exists_adjust h a x).choose_spec
  rcases e with t|t
  · exact .inl (matrix_inj t.symm)
  · exact .inr (matrix_inj (by rw [neg_mat]; exact (neg_neg _).symm.trans (congrArg Neg.neg t.symm)))

end WilliamsSSE.Paper.Central.Criteria
end
