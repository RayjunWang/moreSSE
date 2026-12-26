import Paper.SecondSparse

/-! # Integral centralizers with and without order conditions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]

abbrev ZMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def Later (A : Mat n n) (X : ZMat n) : Prop :=
  ∃ (k : ℕ) (B : Mat n n), X*ints A^k=ints B

theorem Later.one (A : Mat n n) : Later A 1 :=
  ⟨1,A,by rw [one_mul,pow_one]⟩

theorem Later.mul (p : Later A X) (q : Later A Y) (r : Commute (ints A) Y) : Later A (X*Y) := by
  obtain ⟨k,B,x⟩ := p
  obtain ⟨l,C,y⟩ := q
  refine ⟨k+l,B*C,?_⟩
  rw [ints_mul,← x,← y,pow_add,← mul_assoc,mul_assoc X Y,← (r.pow_left k).eq]
  simp only [mul_assoc]

def group (A : Mat n n) (b : Bool) : Subgroup (ZMat n)ˣ where
  carrier := {x | Commute (ints A) x.val ∧ (b=true → Later A x.val ∧ Later A x.inv)}
  one_mem' := ⟨Commute.one_right _,fun _ => ⟨Later.one A,Later.one A⟩⟩
  mul_mem' := by
    intro x y p q
    obtain ⟨s,u⟩ := p
    obtain ⟨t,v⟩ := q
    exact ⟨s.mul_right t,fun e =>
      ⟨(u e).1.mul (v e).1 t,(v e).2.mul (u e).2 s.units_inv_right⟩⟩
  inv_mem' := by
    rintro x ⟨s,u⟩
    exact ⟨s.units_inv_right,fun e => (u e).symm⟩

def matrix (x : group A b) : ZMat n := x.val.val

theorem comm (x : group A b) : Commute (ints A) (matrix x) := x.property.1

theorem matrix_mul (x y : group A b) : matrix (x*y)=matrix x*matrix y := rfl

theorem matrix_one : matrix (1:group A b)=1 := rfl

theorem matrix_inj : Function.Injective (matrix (A:=A) (b:=b)) :=
  fun _ _ e => Subtype.ext (Units.ext e)

theorem mul_inv (x : group A b) : matrix x * matrix x⁻¹ =1 := x.val.val_inv

theorem inv_mul (x : group A b) : matrix x⁻¹ * matrix x =1 := x.val.inv_val

end WilliamsSSE.Paper.Central
end
