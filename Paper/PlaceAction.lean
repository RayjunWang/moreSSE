import Paper.PlaceField

/-! # A commuting rational matrix acts by a field scalar -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable [ir : Fact (Irreducible (poly A))] [NeZero n]

def orbit (A : Mat n n) (v : Fin n → ℚ) : FieldOf A →ₗ[ℚ] (Fin n → ℚ) where
  toFun x := action A x *ᵥ v
  map_add' x y := by rw [map_add,add_mulVec]
  map_smul' a x := by rw [map_smul,smul_mulVec]; rfl

omit [NeZero n] in
theorem orbit_inj {v : Fin n → ℚ} (h : v ≠ 0) : Function.Injective (orbit A v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x eq
  by_contra ne
  apply h
  have u := congrArg (fun y => action A x⁻¹ *ᵥ y) eq
  change action A x⁻¹ *ᵥ (action A x *ᵥ v) = action A x⁻¹ *ᵥ 0 at u
  rwa [mulVec_mulVec,← map_mul,inv_mul_cancel₀ ne,map_one,one_mulVec,mulVec_zero] at u

omit [NeZero n] in
theorem orbit_onto {v : Fin n → ℚ} (h : v ≠ 0) : Function.Surjective (orbit A v) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (orbit_inj h)
  rw [degree,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem represented {U : RatMat n} (c : Commute (rational (ints A)) U) :
    ∃ x, action A x = U := by
  let v : Fin n → ℚ := 1
  have h : v ≠ 0 := one_ne_zero
  obtain ⟨x,e⟩ := orbit_onto (A:=A) h (U *ᵥ v)
  change action A x *ᵥ v = U *ᵥ v at e
  refine ⟨x,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨z,t⟩ := orbit_onto (A:=A) h (Pi.single i 1)
  change action A z *ᵥ v = _ at t
  rw [← t,mulVec_mulVec,← map_mul,mul_comm x,map_mul,← mulVec_mulVec,e,
    mulVec_mulVec,(act_comm c z).eq,← mulVec_mulVec]

end WilliamsSSE.Paper.Central.Criteria
end
