import Paper.BoundaryInvariant
import Paper.ObstructionGroup

/-!
# Polynomial relation pairs with displayed stable lifts
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PresentationArrow
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence Williams.Congruence.Slots
open WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ} {k : ℕ}
  {P Q T : Matrix I I Z}

structure Arrow (e : I ↪ ℕ) (P Q : Matrix I I Z) where
  L : Matrix I I Z
  D : Matrix I I Z
  u : St Z
  v : St Z
  left : Displays e u L
  right : Displays e v D
  relation : L * P = Q * D

namespace Arrow

theorem det_left (a : Arrow e P Q) : a.L.det = 1 :=
  (Transfer.change_ring (RingHom.id Z) a.left).1

theorem det_right (a : Arrow e P Q) : a.D.det = 1 :=
  (Transfer.change_ring (RingHom.id Z) a.right).1

def comp (a : Arrow e P Q) (b : Arrow e Q T) : Arrow e P T where
  L := b.L * a.L
  D := b.D * a.D
  u := b.u * a.u
  v := b.v * a.v
  left := b.left.mul a.left
  right := b.right.mul a.right
  relation := by
    rw [Matrix.mul_assoc,a.relation,← Matrix.mul_assoc,b.relation,Matrix.mul_assoc]

def back (a : Arrow e P Q) : Arrow e Q P where
  L := a.L.adjugate
  D := a.D.adjugate
  u := a.u⁻¹
  v := a.v⁻¹
  left := inv_display a.left (by rw [adjugate_mul,a.det_left,one_smul])
  right := inv_display a.right (by rw [adjugate_mul,a.det_right,one_smul])
  relation := by
    have r := congrArg (fun X => a.L.adjugate * X * a.D.adjugate) a.relation
    rw [← Matrix.mul_assoc,adjugate_mul,a.det_left,one_smul,one_mul,
      Matrix.mul_assoc a.L.adjugate,Matrix.mul_assoc,mul_adjugate,a.det_right,
      one_smul,Matrix.mul_one] at r
    exact r.symm

end Arrow

end WilliamsSSE.Paper.PresentationArrow
end
