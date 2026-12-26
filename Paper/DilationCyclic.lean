import Paper.DilationPair

/-! # The cyclic quotient before and after substitution -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation.Scalar
open Williams WilliamsSSE.Bridge Polynomial Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
open Williams.Layer Williams.PositiveDelay
open Renewal
variable {k c m N : ℕ} {f u v a g : Z}

def unscale (g : Z) : Z →+* Z := eval₂RingHom Polynomial.C (X * -g)

theorem inverse (h : f = 1+(c:Z)*g) :
    (c : Space f)*(-Renewal.red f g)=1 := by
  have w := (congrArg (Renewal.red f) h).symm.trans (Renewal.vanishes f)
  rw [map_add,map_one,map_mul,map_natCast] at w
  linear_combination -w

theorem extX {R : Type} [CommRing R] {u v : Z →+* R} (e : u X = v X) : u=v := by
  apply Polynomial.ringHom_ext
  · intro i
    rw [show Polynomial.C i = (i:Z) by simp,map_intCast,map_intCast]
  exact e

theorem unscale_subst (h : f = 1+(c:Z)*g) :
    ((Renewal.red f).comp (unscale g)).comp (substY c) = Renewal.red f := by
  apply extX
  simp only [RingHom.comp_apply,subst_X,y,map_mul,map_natCast,
    show unscale g X = X * -g by simp [unscale],map_neg]
  rw [mul_assoc,mul_comm _ (c:Space f),inverse h,mul_one]

theorem subst_unscale (h : f = 1+(c:Z)*g) :
    ((Renewal.red (substY c f)).comp (substY c)).comp (unscale g) =
      Renewal.red (substY c f) := by
  have a : substY c f = 1+(c:Z)*substY c g := by rw [h,map_add,map_one,map_mul,map_natCast]
  apply extX
  simp only [RingHom.comp_apply,show unscale g X = X * -g by simp [unscale],
    map_mul,map_neg,subst_X,y,map_natCast]
  rw [mul_assoc,inverse a,mul_one]

def induce (f : Z) (t : Z →+* Z) : Space f →+* Space (t f) :=
  Ideal.Quotient.lift _ ((Renewal.red (t f)).comp t) (by
    intro b h
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [RingHom.comp_apply,map_mul,map_mul,Renewal.vanishes,zero_mul])

theorem mapped (f : Z) (t : Z →+* Z) (a : Z) :
    induce f t (Renewal.red f a) = Renewal.red (t f) (t a) := rfl

theorem bijective (h : f = 1+(c:Z)*g) : Function.Bijective (induce f (substY c)) := by
  have s : ∀ b, Renewal.red f (unscale g (substY c b)) = Renewal.red f b :=
    DFunLike.congr_fun (unscale_subst h)
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := Renewal.surjective f x
    obtain ⟨b,rfl⟩ := Renewal.surjective f y
    rw [mapped,mapped,← sub_eq_zero,← map_sub] at e
    obtain ⟨z,u⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e)
    have t := congrArg ((Renewal.red f).comp (unscale g)) u
    simp only [RingHom.comp_apply,map_sub,map_mul,s,Renewal.vanishes,zero_mul] at t
    exact sub_eq_zero.mp t
  intro x
  obtain ⟨a,rfl⟩ := Renewal.surjective _ x
  exact ⟨Renewal.red f (unscale g a),DFunLike.congr_fun (subst_unscale h) a⟩

def quotientEquiv (h : f = 1+(c:Z)*g) : Space f ≃+* Space (substY c f) :=
  RingEquiv.ofBijective _ (bijective h)

end WilliamsSSE.Paper.Dilation.Scalar
end
