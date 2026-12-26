import Paper.TransportCompose

/-! # Agreement through a high degree identifies the cost with the signed toll -/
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

open Filter WilliamsSSE.Delay
namespace Arrow
variable {r : ℕ}

def aligned (p : Arrow h e P Q a b U V v) (t : 0 < K)
    (w : r ∉ List.ofFn e) (c : Elementary.layer P 0=1)
    (g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q) : Lifts e K P Q a b where
  toPair := p.toPair
  u := p.lhs
  v := p.rhs
  left_lift := p.left_lift
  right_lift := p.right_lift
  W := chart K r e P
  src := chart_preserves t e c w
  dst := by rw [← g];exact chart_preserves t e c w

theorem central_strip (h : 0 < N) (v : SG.Vector N) :
    strip (aug h) (encode h v).val=(encode h v).val := by
  have u : push (aug h) (encode h v).val=1 := (encode h v).property.2
  rw [strip,u,map_one,inv_one,mul_one]

theorem lowered (p : Arrow h e P Q a b (chart N r e P) (chart N r e Q) v)
    (s : N ≤ K) (t : 0 < K)
    (w : r ∉ List.ofFn e) (c : Elementary.layer P 0=1)
    (d : Elementary.layer Q 0=1) (g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q) :
    push (downgrade s) ((p.aligned t w c g).relative t)=(encode h v).val := by
  rw [Lifts.relative,strip_downgrade s h]
  have z : (p.aligned t w c g).raw=Character.comparison (reduce K)
      (chart K r e P) (chart K r e Q) p.lhs p.rhs := by
    rw [← chart_eq g];rfl
  rw [z,comparison_drop s h c d,p.comparison,central_strip]

theorem observed (p : Arrow h e P Q a b (chart N r e P) (chart N r e Q) v)
    (s : N < k) (w : r ∉ List.ofFn e) (sz : 4 ≤ Fintype.card (Fin n))
    (c : Elementary.layer P 0=1) (d : Elementary.layer Q 0=1)
    (x : Model P a) (y : Model Q b)
    (g : (reduce (k+k)).mapMatrix P=(reduce (k+k)).mapMatrix Q) :
    ∀ᶠ H : ℕ in atTop, ∀ {m : ℕ} (o : Fin m ≃ Site H (Fin n)),
      Stack.toll N o P Q a b=v := by
  have t : 0 < k+k := by omega
  filter_upwards [Layers.comparison h s c d x y sz (p.aligned t w c g)] with H z
  intro m o
  exact (encode_bijective h).1 (Subtype.ext ((z o).trans
    (p.lowered (by omega) t w c d g)))

end Arrow

end WilliamsSSE.Paper.Transport
end
