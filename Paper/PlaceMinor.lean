import Paper.PlaceBound

/-! # A square minor of the matrix of test characters -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable {G : Type} [CommGroup G] [Fact p.Prime]

abbrev Check (G : Type) [CommGroup G] (p : ℕ) := G →* Multiplicative (ZMod p)

def bundle (t : Fin d → Check G p) : G →* Multiplicative (Fin d → ZMod p) where
  toFun x := Multiplicative.ofAdd (fun i => (t i x).toAdd)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    change (t i 1).toAdd=0
    rw [map_one];rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext i
    change (t i (x*y)).toAdd=(t i x).toAdd+(t i y).toAdd
    rw [map_mul];rfl

def minor (t : Fin d → Check G p) (u : Fin d → G) : Matrix (Fin d) (Fin d) (ZMod p) :=
  Matrix.of fun i j => (t i (u j)).toAdd

def combine (u : Fin d → G) (z : Fin d → ZMod p) : G := ∏ j, (u j)^(z j).val

theorem minor_apply (t : Fin d → Check G p) (u : Fin d → G) (z : Fin d → ZMod p) :
    (bundle t (combine u z)).toAdd = minor t u *ᵥ z := by
  funext i
  change (t i (combine u z)).toAdd = _
  rw [combine,map_prod,Matrix.mulVec,dotProduct]
  change (∑ j, (t i (u j ^ (z j).val)).toAdd) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow,toAdd_pow,← Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_zmod_val,smul_eq_mul,mul_comm]
  rfl

theorem all_values {t : Fin d → Check G p} {u : Fin d → G}
    (e : (minor t u).det ≠ 0) (x : Fin d → ZMod p) :
    ∃ z : Fin d → ZMod p, (bundle t (combine u z)).toAdd = x := by
  have a : IsUnit (minor t u) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr e)
  obtain ⟨z,b⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr a x
  exact ⟨z,(minor_apply t u z).trans b⟩

end WilliamsSSE.Paper.Central.Criteria
end
