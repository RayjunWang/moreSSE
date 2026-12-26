import Paper.ThetaScalar
import Mathlib.Tactic.Group

/-! # Factoring a comparison through an intermediate unimodular matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Theta
open Williams WilliamsSSE.Bridge Polynomial Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
open Williams.Layer Williams.PositiveDelay
open Renewal _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar Layers
variable {k c m N : ℕ} {f u v a g : Z}

theorem mul_diag (f g : Z) : diag (f*g)=diag f * diag g := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Renewal.diag,Matrix.mul_apply,Fin.sum_univ_two]

theorem normal_product {y z : St (RingAt k)}
    (s : Preserves ids y ((reduce k).mapMatrix (diag f)))
    (t : Preserves ids z ((reduce k).mapMatrix (diag g))) :
    Preserves ids (y*z) ((reduce k).mapMatrix (diag (f*g))) := by
  rw [mul_diag,map_mul]
  constructor
  · intro w
    rw [map_mul,Equiv.Perm.mul_apply,s.rows,t.rows,mulVec_mulVec]
  · intro w
    rw [map_mul,Equiv.Perm.mul_apply,t.columns,s.columns,mulVec_mulVec]

theorem split_word {G : Type} [Group G] (y z a b c : G)
    (h : Commute (y⁻¹ * a * y * b⁻¹) z) :
    (y*z)⁻¹ * a * (y*z) * c⁻¹ =
      (y⁻¹ * a * y * b⁻¹)*(z⁻¹ * b * z * c⁻¹) := by
  calc
    _ = (z⁻¹ * (y⁻¹*a*y*b⁻¹) * z) * (z⁻¹*b*z*c⁻¹) := by group
    _ = _ := by rw [mul_assoc z⁻¹ _ z,h.eq,← mul_assoc z⁻¹ z,inv_mul_cancel,one_mul]

theorem pair_left (e : u*v=1+a*(f*g)) : u*v=1+(a*g)*f := by
  rw [e,mul_assoc a,mul_comm g]

theorem J_split :
    J f u (a*g) v * diag g = diag g * J (f*g) u a v := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [J,Renewal.diag,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

theorem J_action (u v a f g : Z) :
    Marks.cols (marks g) (J f u (a*g) v)=times (Renewal.red g u) ∘ marks g := by
  funext i
  fin_cases i <;> simp [Marks.cols,Marks.ev,Matrix.col,J,Fin.sum_univ_two,marks,times_apply,
    reduce_smul]


end WilliamsSSE.Paper.Theta
end
