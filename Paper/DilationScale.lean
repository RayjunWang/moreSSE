import Paper.DilationGraph

/-! # Substitution in the relative Steinberg group -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
variable {M : Type} [AddCommGroup M] [Module Z M] {g : Fin m → M} {x : M}
  {f : Fin 2 → M}
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Rotation (ids F L D)

def substY (c : ℕ) : Z →+* Z := eval₂RingHom Polynomial.C (y c)

theorem subst_X (c : ℕ) : substY c X = y c := by simp [substY]

def scale (c N : ℕ) : RingAt N →+* RingAt N :=
  Ideal.Quotient.lift _ ((reduce N).comp (substY c))
    (descends _ (by rw [RingHom.comp_apply,subst_X,y,map_mul,mul_pow,
                     show reduce N X = tau N from rfl,tau_nil,zero_mul]))

theorem scale_reduce (c N : ℕ) (f : Z) :
    scale c N (reduce N f) = reduce N (substY c f) := rfl

theorem scale_tau (c N : ℕ) : scale c N (tau N) = tau N * (c:RingAt N) := by
  rw [tau,scale_reduce,subst_X,y,map_mul,map_natCast]

theorem ring_ext {R : Type} [CommRing R] {f g : RingAt N →+* R}
    (e : f (tau N) = g (tau N)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro i
    change f (reduce N (Polynomial.C i)) = g (reduce N (Polynomial.C i))
    rw [show Polynomial.C i = (i:Z) by simp,
      map_intCast,map_intCast,map_intCast]
  exact e

theorem aug_scale (c : ℕ) (hn : 0 < N) : (aug hn).comp (scale c N) = aug hn :=
  ring_ext (by rw [RingHom.comp_apply,scale_tau,map_mul,aug_zero,zero_mul])

theorem down_scale (c : ℕ) (h : N ≤ k) :
    (downgrade h).comp (scale c k) = (scale c N).comp (downgrade h) :=
  ring_ext (by rw [RingHom.comp_apply,RingHom.comp_apply,scale_tau,downgrade_tau,
    map_mul,map_natCast,downgrade_tau,scale_tau])

theorem scale_mul (c m N : ℕ) : (scale m N).comp (scale c N) = scale (m*c) N :=
  ring_ext (by rw [RingHom.comp_apply,scale_tau,map_mul,map_natCast,scale_tau,scale_tau,
    Nat.cast_mul,mul_assoc])

theorem aug_map (c : ℕ) (hn : 0 < N) (z : St (RingAt N)) :
    push (aug hn) (push (scale c N) z) = push (aug hn) z := by
  rw [← MonoidHom.comp_apply,push_comp,aug_scale]

def sigma (hn : 0 < N) (c : ℕ) : Layers.relativeGroup N hn →* Layers.relativeGroup N hn where
  toFun v := ⟨push (scale c N) v.val,kernel_any _ v.property.1,
    (aug_map c hn _).trans v.property.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem down_rot (c j : ℕ) (h : N ≤ k) :
    push (downgrade h) (push (scale c k) (rot k j)) = push (scale c N) (rot N j) := by
  rw [← MonoidHom.comp_apply,push_comp,down_scale,← push_comp,
    MonoidHom.comp_apply,rot_push]

end WilliamsSSE.Paper.Dilation
end
