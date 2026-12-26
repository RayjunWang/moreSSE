import Paper.TransportPair

/-! # Composition and reversal with the exact central value -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transport
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Williams.Congruence Williams.Congruence.Slots WilliamsSSE.Bridge
open Williams.StationaryTriangles Layers SchurLift
variable {n N k K : ℕ} {e : Fin n ↪ ℕ} {h : 0 < N}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q D : Matrix (Fin n) (Fin n) Z} {a b c : Fin n → M}
  {U V W : St (RingAt N)} {v w : SG.Vector N}

theorem chain (f g r s : St Z)
    (x : Character.comparison (reduce N) U V f g=(encode h v).val)
    (y : Character.comparison (reduce N) V W r s=(encode h w).val) :
    Character.comparison (reduce N) U W (r*f) (s*g)=(encode h (v+w)).val := by
  have a := (central h v (W⁻¹ * push (reduce N) r * V)).eq
  rw [encode_add,Subgroup.coe_mul,← x,← y]
  rw [← x] at a
  unfold Character.comparison at a ⊢
  rw [map_mul,map_mul,← mul_assoc _ (W⁻¹ * push (reduce N) r * V),a]
  group

theorem backwards (f g : St Z)
    (x : Character.comparison (reduce N) U V f g=(encode h v).val) :
    Character.comparison (reduce N) V U f⁻¹ g⁻¹=(encode h (-v)).val := by
  have a := (central h v (U⁻¹ * (push (reduce N) f)⁻¹ * V)).eq
  rw [encode_neg,Subgroup.coe_inv,← x]
  rw [← x] at a
  apply eq_inv_of_mul_eq_one_right
  unfold Character.comparison at a ⊢
  rw [map_inv,map_inv,inv_inv,← mul_assoc _ (U⁻¹ * (push (reduce N) f)⁻¹ * V),a]
  group

namespace Arrow

def refl (h : 0 < N) (e : Fin n ↪ ℕ) (P : Matrix (Fin n) (Fin n) Z)
    (a : Fin n → M) (U : St (RingAt N)) : Arrow h e P P a a U U 0 where
  toPair := identity P a
  lhs := 1
  rhs := 1
  left_lift := Displays.one _
  right_lift := Displays.one _
  comparison := by simp [Character.comparison,encode_zero]

def join (p : Arrow h e P Q a b U V v) (q : Arrow h e Q D b c V W w) :
    Arrow h e P D a c U W (v+w) where
  toPair := compose p.toPair q.toPair
  lhs := q.lhs*p.lhs
  rhs := q.rhs*p.rhs
  left_lift := q.left_lift.mul p.left_lift
  right_lift := q.right_lift.mul p.right_lift
  comparison := chain _ _ _ _ p.comparison q.comparison

def inv (p : Arrow h e P Q a b U V v) :
    Arrow h e Q P b a V U (-v) where
  toPair := reverse p.toPair
  lhs := p.lhs⁻¹
  rhs := p.rhs⁻¹
  left_lift := inv_display p.left_lift (Detection.backward p.det)
  right_lift := inv_display p.right_lift (Detection.backward p.det')
  comparison := backwards _ _ p.comparison

end Arrow

end WilliamsSSE.Paper.Transport
end
