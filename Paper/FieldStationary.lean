import Paper.FieldRepresentatives

/-! # The stationary setting with two commuting rational automorphisms -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}
variable {Ω ι : Type} [Field Ω] [CharZero Ω] {z : Ω} {A : End ℚ M} {a : ι → Ω}

def stationary (A u : M ≃ₗ[ℚ] M) (h : ∀ x, A (u x)=u (A x)) : System M 0 where
  A := A.toLinearMap.restrictScalars ℤ
  U := u.toLinearMap.restrictScalars ℤ
  V := u.symm.toLinearMap.restrictScalars ℤ
  comm := LinearMap.ext h
  rev := by
    apply LinearMap.ext
    intro x
    change A (u.symm x)=u.symm (A x)
    apply u.injective
    rw [← h,u.apply_symm_apply,u.apply_symm_apply]
  left := by rw [pow_zero];exact LinearMap.ext (fun x => u.symm_apply_apply x)
  right := by rw [pow_zero];exact LinearMap.ext (fun x => u.apply_symm_apply x)

def station (A : M ≃ₗ[ℚ] M) (D : Submodule ℤ M) :=
  {x | ∃ n : ℕ, (A.toLinearMap^n) x ∈ D}

theorem localized_station (A : M ≃ₗ[ℚ] M) (D : Submodule ℤ M) :
    Localized (A.toLinearMap.restrictScalars ℤ) D=station A D := by
  ext x
  change (∃ n : ℕ, ((A.toLinearMap.restrictScalars ℤ)^n) x ∈ D) ↔ _
  simp only [station,Set.mem_ofPred_eq,show ∀ n : ℕ, (A.toLinearMap.restrictScalars ℤ)^n =
    (A.toLinearMap^n).restrictScalars ℤ from fun n =>
    (map_pow (restrictRing ℚ M) A.toLinearMap n).symm,LinearMap.restrictScalars_apply]

theorem stationary_admits (A u : M ≃ₗ[ℚ] M) (h : ∀ x, A (u x)=u (A x))
    (D : Submodule ℤ M) (d : D.FG) (l : Submodule.span ℚ (D:Set M)=⊤)
    (w : ∀ x ∈ D, A x ∈ D) (e : u '' station A D=station A D) :
    Admits (stationary A u h) D := by
  refine ⟨d,(full_iff D).mpr l,fun x p => w x p,?_,?_⟩
  · change Set.MapsTo u (Localized (A.toLinearMap.restrictScalars ℤ) D)
      (Localized (A.toLinearMap.restrictScalars ℤ) D)
    rw [localized_station]
    exact Set.mapsTo_iff_image_subset.mpr e.le
  change Set.MapsTo u.symm (Localized (A.toLinearMap.restrictScalars ℤ) D)
    (Localized (A.toLinearMap.restrictScalars ℤ) D)
  rw [localized_station]
  intro x p
  obtain ⟨y,t,rfl⟩ := e.ge p
  rwa [u.symm_apply_apply]

end WilliamsSSE.Paper.LatticeCharacter
end
