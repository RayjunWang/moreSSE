import Paper.CentralChar
import Paper.PlaceCharacter
import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Simple roots at the seven indicated residue places -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable {g : Fin n → ℤ} {R : Type} [CommRing R]

open Criteria

theorem reduced_char (A : Mat n n) (l : ℕ) :
    (Criteria.reduce l (ints A)).charpoly = (ints A).charpoly.map (Int.castRingHom (ZMod l)) :=
  Matrix.charpoly_map _ _

theorem simple_test [Fact l.Prime] {P : (ZMod l)[X]} {z : ZMod l}
    (h : P.eval z=0) (s : P.derivative.eval z ≠ 0) : P.rootMultiplicity z = 1 := by
  have w : 0 < P.rootMultiplicity z := rootMultiplicity_pos'.mpr
    ⟨by rintro rfl; simp at s,h⟩
  by_contra b
  have e := isRoot_iterate_derivative_of_lt_rootMultiplicity
    (show 1 < P.rootMultiplicity z from by omega)
  exact s e

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem Model5.simple_roots :
    Criteria.Simple Model5.A (10:ZMod 19) ∧
    Criteria.Simple Model5.A (6:ZMod 23) := by
  constructor <;> rw [Criteria.Simple,reduced_char,Model5.both_char.1,Model5.polynomial_eq]
  all_goals
    apply simple_test <;>
      simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
        Polynomial.map_one,Polynomial.map_ofNat,derivative_sub,derivative_mul,derivative_X_pow,
        derivative_ofNat,derivative_one,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_ofNat,
        eval_one,eval_add,eval_zero] <;> decide +kernel

theorem Model7.simple_roots :
    Criteria.Simple Model7.A (2:ZMod 17) ∧ Criteria.Simple Model7.A (4:ZMod 17) ∧
    Criteria.Simple Model7.A (3:ZMod 41) ∧ Criteria.Simple Model7.A (1:ZMod 11) ∧
    Criteria.Simple Model7.A (10:ZMod 11) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    rw [Criteria.Simple,reduced_char,Model7.both_char.1,Model7.polynomial_eq]
    apply simple_test <;>
      simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_X,Polynomial.map_one,Polynomial.map_ofNat,derivative_sub,derivative_mul,
        derivative_X_pow,derivative_ofNat,derivative_one,derivative_X,derivative_add,
        eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_ofNat,eval_one,eval_add,eval_zero] <;>
      decide +kernel

end WilliamsSSE.Paper.Central
end
