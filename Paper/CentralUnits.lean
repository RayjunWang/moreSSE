import Paper.CentralFrame
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! # The rank bound via the quotient of integral units by torsion -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
variable {G L T : Type} [Group G] [AddCommGroup L] [AddCommGroup T]
  {f : G →* Multiplicative L} {χ : G →* Multiplicative T}
open NumberField
variable {K : Type} [Field K] [NumberField K]

local instance modInt : Module ℤ (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)) :=
  AddCommGroup.toIntModule (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))

abbrev Log (K : Type) [Field K] [NumberField K] := Fin (NumberField.Units.rank K) → ℤ

def discard (K : Type) [Field K] [NumberField K] : (𝓞 K)ˣ →* Multiplicative (Log K) where
  toFun x := Multiplicative.ofAdd ((NumberField.Units.basisModTorsion K).equivFun
    (Additive.ofMul (QuotientGroup.mk x)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    exact map_zero (NumberField.Units.basisModTorsion K).equivFun
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    exact map_add (NumberField.Units.basisModTorsion K).equivFun
      (Additive.ofMul (QuotientGroup.mk x)) (Additive.ofMul (QuotientGroup.mk y))

theorem log_dimension (K : Type) [Field K] [NumberField K] :
    Module.finrank ℤ (Log K) = NumberField.Units.rank K := by
  unfold Log
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem signs (o : Odd (Module.finrank ℚ K)) (φ : G →* (𝓞 K)ˣ)
    {x : G} (t : x ∈ ((discard K).comp φ).ker) :
    φ x=1 ∨ φ x= -1 := by
  have e : (QuotientGroup.mk (φ x) : (𝓞 K)ˣ ⧸ NumberField.Units.torsion K) = 1 := by
    apply Additive.ofMul.injective
    apply (NumberField.Units.basisModTorsion K).equivFun.injective
    exact (congrArg Multiplicative.toAdd t).trans
      (map_zero (NumberField.Units.basisModTorsion K).equivFun).symm
  exact NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank o
    ⟨φ x,(QuotientGroup.eq_one_iff _).mp e⟩

theorem test_units (o : Odd (Module.finrank ℚ K)) (φ : G →* (𝓞 K)ˣ)
    (inj : Function.Injective φ) (bound : NumberField.Units.rank K ≤ d)
    (u : Test G) (v : Fin d → Test G) (g : Fin d → G)
    (neg : ∀ x, φ x= -1 → u x=1 ∧ ∀ i, v i x=1)
    (off : ∀ i, u (g i) = 1)
    (unit : ∀ i j, (v i (g j)).toAdd = if j=i then (1:Bit) else 0)
    (x : G) : u x=1 := by
  refine detect (f:=(discard K).comp φ) u v ((log_dimension K).le.trans bound) ?_
    (frames u v g off unit) x
  intro y t
  rcases signs o φ t with e | e
  · have w := inj (e.trans (map_one φ).symm)
    simp [w]
  exact neg y e

end WilliamsSSE.Paper.Central
end
