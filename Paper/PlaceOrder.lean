import Paper.PlaceUnit

/-! # The two signs of an integral centralizer unit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}

theorem later_of_plus (e : Commute (ints A) M) (h : Plus (ints A) M) : Later A M := by
  obtain ⟨k,a⟩ := h
  refine ⟨k,natural (ints A^k*M),?_⟩
  rw [(e.pow_left k).eq]
  exact (ints_nat (fun i j => (show 0 < (M*ints A^k) i j by
    rw [← (e.pow_left k).eq]; exact a i j).le)).symm

theorem signed_cases (h : PrimitiveGraph A) (x : group A false) :
    Later A (matrix x) ∨ Later A (-matrix x) := by
  have c := comm x
  rcases Orientation.polarity (k:=0) h h c.eq
      ((mul_inv x).trans (pow_zero _).symm) ((inv_mul x).trans (pow_zero _).symm) with a | a
  · exact Or.inl (later_of_plus c a)
  · exact Or.inr (later_of_plus c.neg_right a)

theorem minus_forbidden [NeZero n] (a : IsUnit (ints A)) : ¬ Later A (-1) := by
  rintro ⟨k,B,y⟩
  rw [neg_mul,one_mul,← ints_pow] at y
  have t : ints (A^k) = 0 := by
    ext i j
    have q := congrFun (congrFun y i) j
    change -((A^k) i j : ℤ)=(B i j:ℤ) at q
    change ((A^k) i j:ℤ)=0
    omega
  rw [ints_pow] at t
  exact (a.pow k).ne_zero t

theorem ordered_inverse [NeZero n] (h : PrimitiveGraph A) (a : IsUnit (ints A))
    (x : group A false) (g : Later A (matrix x)) : Later A (matrix x⁻¹) := by
  rcases signed_cases h x⁻¹ with p|p
  · exact p
  have t := g.mul p (comm x⁻¹).neg_right
  rw [mul_neg,mul_inv] at t
  exact (minus_forbidden a t).elim

def includeOrder (A : Mat n n) : group A true →* group A false where
  toFun x := ⟨x.val,x.property.1,by simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def negative (A : Mat n n) : group A false :=
  ⟨-1,(Commute.one_right _).neg_right,by simp⟩

theorem neg_mat (x : group A false) : matrix (negative A * x) = -matrix x := by
  rw [matrix_mul,show matrix (negative A) = -1 by rfl,neg_mul,one_mul]

theorem neg_square (A : Mat n n) : (negative A)^2=1 := by
  apply matrix_inj
  rw [pow_two,neg_mat,show matrix (negative A) = -1 by rfl,neg_neg,matrix_one]

end WilliamsSSE.Paper.Central.Criteria
end
