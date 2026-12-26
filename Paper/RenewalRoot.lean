import Paper.RenewalLift

/-! # Identifying the first visible cyclic coordinate with its sign -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
variable {c : Z}
open Williams.Layer
variable {R : Type} [CommRing R] {a b : R}

private theorem ne : (0:ℕ) ≠ 1 := by decide

theorem cancel_left (b : R) :
    leftWord 1 (1+b) = root 1 0 (-1) * (root 0 1 b)⁻¹ := by
  rw [leftWord,swap,← mul_assoc,← mul_assoc,← radd ne,neg_add_cancel,rzero ne,one_mul,
    mul_assoc,← radd ne,show (1:R)+-(1+b) = -b by ring,rneg ne b]

theorem commute_top (h : b*a = 0) :
    root 1 0 (-(1-a)) * root 0 1 (-b) * root 1 0 (-a) =
      top b a * leftWord 1 (1+b) := by
  let t := root 1 0 a
  let u := root 0 1 b
  have q (w : St R) : Commute (top b a) w := opp_comm ne h w
  have c : t * u⁻¹ = top b a * (u⁻¹ * t) :=
    inverse_reverse (bracket_mul u t) (q u)
  rw [cancel_left,show -(1-a) = (-1:R)+a by ring,radd ne.symm,rneg ne b,rneg ne.symm a]
  change root 1 0 (-1) * t * u⁻¹ * t⁻¹ =
    top b a * (root 1 0 (-1) * u⁻¹)
  rw [mul_assoc _ t,c,← mul_assoc _ (top b a),← (q _).eq,mul_assoc,
    mul_inv_cancel_right,mul_assoc]

theorem first_symbol (h : b*a = 0) :
    leftWord 1 (1+b) *
      (root 1 0 (-(1-a)) * root 0 1 (-b) * root 1 0 (-a))⁻¹ =
      (top b a)⁻¹ := by
  rw [commute_top h,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

end WilliamsSSE.Paper.Renewal
end
