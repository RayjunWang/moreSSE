import Paper.ArrowCharge

/-!
# Composition, transport and independence of the common lift
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PresentationArrow
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence Williams.Congruence.Slots
open WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ} {k : ℕ}
  {P Q T : Matrix I I Z}

namespace Arrow
variable {x : Frame k e P} {y : Frame k e Q} {z : Frame k e T}

theorem additive (a : Arrow e P Q) (b : Arrow e Q T) (h : 0 < k)
    (s : x.Matches y) (r : y.Matches z) :
    (a.comp b).charge h (s.trans r) = a.charge h s + b.charge h r := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Character.compose (Truncation.reduce k) (aug h) z.W b.u b.v (a.central s)

theorem common (a : Arrow e P Q) (h : 0 < k) (s : x.Matches y)
    {x' : Frame k e P} {y' : Frame k e Q} (s' : x'.Matches y')
    (same : x.W = y.W) (same' : x'.W = y'.W) (eq : project x.W = project x'.W) :
    a.charge h s = a.charge h s' := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change Character.omega (Truncation.reduce k) (aug h) x.W y.W a.u a.v =
    Character.omega (Truncation.reduce k) (aug h) x'.W y'.W a.u a.v
  rw [← same,← same']
  exact Character.change_common _ _ _ _ eq

theorem transport (a : Arrow e P Q) (b : Arrow e Q Q) (h : 0 < k) (s : x.Matches y) :
    ((a.comp b).comp a.back).charge h x.refl = b.charge h y.refl := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change Character.omega (Truncation.reduce k) (aug h) x.W x.W
    (a.u⁻¹ * (b.u * a.u)) (a.v⁻¹ * (b.v * a.v)) = _
  rw [← mul_assoc,← mul_assoc]
  exact Character.conjugate _ _ (a.central s) (b.central y.refl)

end Arrow

end WilliamsSSE.Paper.PresentationArrow
end
