import Paper.SmallLists

/-! # The two evaluations and comaximality checks in the cyclic presentations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}
variable {l : List ℕ} {c : PairTable}

theorem quartic_evaluation :
    quartic.eval₂ (Int.castRingHom ℚ) (1/4:ℚ) = 2 := by
  norm_num [quartic,eval₂_add,eval₂_mul,eval₂_pow]

theorem cubic_evaluation :
    cubic.eval₂ (Int.castRingHom ℚ) (1/9:ℚ) = 364/243 := by
  norm_num [cubic,eval₂_add,eval₂_mul,eval₂_pow]

theorem quartic_unit : Theta.Invertible (Theta.factor 4) quartic := by
  refine ⟨2*X,-1-2*X-4*X^2-4*X^3-6*X^4,?_⟩
  norm_num [Theta.factor,quartic]
  ring

theorem cubic_nonunit : ¬ Theta.Invertible (Theta.factor 9) cubic := by
  rintro ⟨v,c,t⟩
  have b := congrArg (Polynomial.eval (1:ℤ)) t
  norm_num [Theta.factor,cubic] at b
  omega

end WilliamsSSE.Paper.SmallGraphs
end

