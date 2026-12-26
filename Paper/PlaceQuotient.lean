import Paper.PlaceLattice
import Mathlib.LinearAlgebra.FreeModule.ModN

/-! # Prime-power quotients and linear characters of the sign lattice -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable {G : Type} [CommGroup G] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- The written-multiplicatively quotient G / G^p, in additive notation. -/
abbrev Powers (G : Type) [CommGroup G] (p : ℕ) := ModN (Additive G) p

def project (G : Type) [CommGroup G] (p : ℕ) : G →* Multiplicative (Powers G p) :=
  MonoidHom.toAdditiveLeft.symm (ModN.mkQ p)

theorem project_onto : Function.Surjective (project G p) := by
  intro x
  obtain ⟨y,e⟩ := (LinearMap.range (LinearMap.lsmul ℤ (Additive G) (p : ℤ))).mkQ_surjective x.toAdd
  exact ⟨y.toMul,Multiplicative.toAdd.injective e⟩

theorem project_eq (x : G) : project G p x = 1 ↔ ∃ y, y^p=x := by
  let S := LinearMap.range (LinearMap.lsmul ℤ (Additive G) (p : ℤ))
  change (Submodule.Quotient.mk (Additive.ofMul x) : Additive G ⧸ S) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y,h⟩
    simp only [LinearMap.lsmul_apply,natCast_zsmul] at h
    exact ⟨y.toMul,congrArg Additive.toMul h⟩
  · rintro ⟨y,rfl⟩
    exact ⟨Additive.ofMul y,by rw [LinearMap.lsmul_apply,natCast_zsmul]; rfl⟩

def linearize {L : Type} [AddCommGroup L] (f : L →+ V) : ModN L p →ₗ[ZMod p] V :=
  ModN.liftEquiv'.symm ⟨f,fun _ => ZModModule.char_nsmul_eq_zero p _⟩

theorem linearize_mk {L : Type} [AddCommGroup L] (f : L →+ V) (x : L) :
    linearize (p:=p) f (ModN.mkQ p x) = f x := rfl

def linear (u : G →* Multiplicative V) : Powers G p →ₗ[ZMod p] V :=
  linearize u.toAdditiveLeft

theorem linear_apply (u : G →* Multiplicative V) (x : G) :
    linear (p:=p) u (project G p x).toAdd = (u x).toAdd := rfl

theorem mod_dimension (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    [Fact p.Prime] : Module.finrank (ZMod p) (ModN L p) = Module.finrank ℤ L := by
  let b := ModN.basis (n:=p) (Module.finBasis ℤ L)
  rw [Module.finrank_eq_card_basis b,Fintype.card_fin]

end WilliamsSSE.Paper.Central.Criteria
end
