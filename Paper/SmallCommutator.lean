import Paper.SmallTags

/-! # Factorization of the six roots and their third-level value -/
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

theorem six (t : R) :
    root 0 1 t * root 1 0 (t^2) * root 0 1 (t^2-t) * root 1 0 (-t) *
      root 0 1 (-(t^2)) * root 1 0 (t-t^2) =
    top t (t^2) * root 1 0 (t^2) * top (t^2) (-t) * root 1 0 (-(t^2)) := by
  simp only [top,opp,bracket,sub_eq_neg_add (t^2) t,sub_eq_add_neg t (t^2),
    radd (by decide : 0 ≠ 1),radd (by decide : 1 ≠ 0),
    rneg (by decide : 0 ≠ 1),rneg (by decide : 1 ≠ 0)]
  group

theorem six_value (t : R) (e : t^3=0) :
    root 0 1 t * root 1 0 (t^2) * root 0 1 (t^2-t) * root 1 0 (-t) *
      root 0 1 (-(t^2)) * root 1 0 (t-t^2) = top (t^2) t := by
  have h : t^2*(-t)=0 := by rw [mul_neg,← pow_succ,e,neg_zero]
  have d : Commute (top (t^2) (-t)) (root 1 0 (t^2)) := opp_comm (by decide) h _
  rw [six,mul_assoc _ (root 1 0 (t^2)),← d.eq,← mul_assoc,
    rneg (by decide : 1 ≠ 0),mul_inv_cancel_right,swapped t e]

end WilliamsSSE.Paper.SmallGraphs
end

