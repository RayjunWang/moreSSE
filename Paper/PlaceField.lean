import Paper.CentralProfile
import Paper.OrientationSign

/-! # Representing the field of a rationally irreducible matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}

abbrev RatMat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def rational : ZMat n →+* RatMat n := (Int.castRingHom ℚ).mapMatrix

theorem rat_inj : Function.Injective (@rational n) := by
  intro U V h
  ext i j
  exact Int.cast_injective (α := ℚ) (congrArg (fun X => X i j) h)

def poly (A : Mat n n) := (rational (ints A)).charpoly

abbrev FieldOf (A : Mat n n) := AdjoinRoot (poly A)

def action (A : Mat n n) : FieldOf A →ₐ[ℚ] RatMat n :=
  Ideal.Quotient.liftₐ (Ideal.span {poly A}) (aeval (rational (ints A))) (by
    intro f h
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,poly,aeval_self_charpoly,zero_mul])

theorem action_mk (A : Mat n n) (f : ℚ[X]) :
    action A (AdjoinRoot.mk _ f) = aeval (rational (ints A)) f := rfl

theorem act_comm {U : RatMat n} (c : Commute (rational (ints A)) U) (x : FieldOf A) :
    Commute (action A x) U := by
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [action_mk]
  induction f using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add]; exact a.add_left b
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    exact (show Commute (algebraMap ℚ (RatMat n) a) U from Algebra.commutes a U).mul_left (c.pow_left j)

variable [ir : Fact (Irreducible (poly A))]

include ir in
theorem degree : Module.finrank ℚ (FieldOf A) = n := by
  have h := ir.out.ne_zero
  rw [(AdjoinRoot.powerBasis h).finrank,AdjoinRoot.powerBasis_dim]
  simp only [poly,charpoly_natDegree_eq_dim,Fintype.card_fin]

end WilliamsSSE.Paper.Central.Criteria
end
