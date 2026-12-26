import Paper.PlaceMinor

/-! # A nonzero minor meeting the logarithmic bound generates modulo powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable {G : Type} [CommGroup G] [Fact p.Prime]

variable {t : Fin d → Check G p} {u : Fin d → G}

def Complete (p : ℕ) (u : Fin d → G) :=
  ∀ x, ∃ (z : Fin d → ZMod p) (y : G), x=combine u z * y^p

theorem basis_of_minor [Module.Finite (ZMod p) (Powers G p)]
    (w : Module.finrank (ZMod p) (Powers G p) ≤ d) (e : (minor t u).det ≠ 0) :
    Function.Bijective (linear (p:=p) (bundle t)) := by
  have a : Function.Surjective (linear (p:=p) (bundle t)) := by
    intro x
    obtain ⟨z,b⟩ := all_values e x
    exact ⟨(project G p (combine u z)).toAdd,b⟩
  have r : Module.finrank (ZMod p) (Powers G p) = Module.finrank (ZMod p) (Fin d → ZMod p) := by
    apply le_antisymm _ (LinearMap.finrank_le_finrank_of_surjective a)
    rwa [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank r).mpr a,a⟩

theorem complete_of_minor [Module.Finite (ZMod p) (Powers G p)]
    (w : Module.finrank (ZMod p) (Powers G p) ≤ d) (e : (minor t u).det ≠ 0) :
    Complete p u := by
  intro x
  obtain ⟨z,a⟩ := all_values e (bundle t x).toAdd
  have b : project G p (combine u z) = project G p x :=
    Multiplicative.toAdd.injective ((basis_of_minor w e).1 a)
  have h : project G p ((combine u z)⁻¹ * x) = 1 := by
    rw [map_mul,map_inv,b,inv_mul_cancel]
  obtain ⟨y,u'⟩ := (project_eq _).mp h
  exact ⟨z,y,by rw [u',mul_inv_cancel_left]⟩

end WilliamsSSE.Paper.Central.Criteria
end
