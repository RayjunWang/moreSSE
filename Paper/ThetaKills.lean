import Paper.ThetaLinear

/-! # Bounding the full signed self-image for the repeated factors -/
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

def Bound (f : Z) (H : AddSubgroup (SG.Vector N)) : Prop :=
  ∀ (q : f.coeff 0=1) (u : Z), Invertible f u → theta N q u ∈ H

theorem two (q : g.coeff 0=1) (w : f=factor 4*g^2) :
    Bound (N:=2) f ⊥ := by
  subst f
  intro _ u h
  rw [add (by decide : 0 < 2) (first 4) (based_pow q _) h,
    power (by decide : 0 < 2) q h.factors.2,linear_two h.factors.1,double_zero,add_zero]
  exact AddSubgroup.zero_mem _

theorem three (q : g.coeff 0=1) (w : f=factor 9*g^3) :
    Bound (N:=3) f (away 3 _) := by
  subst f
  intro _ u h
  rw [add (by decide : 0 < 3) (first 9) (based_pow q _) h,
    power (by decide : 0 < 3) q h.factors.2]
  refine (away 3 _).add_mem (linear_three h.factors.1) ⟨2,by decide,?_⟩
  rw [← mul_smul,show 2*3=Nat.card (SG.Vector 3) by rw [vectors_card];rfl]
  exact card_nsmul_eq_zero'

theorem Bound.action {H : AddSubgroup (SG.Vector N)} (b : Bound f H) (q : f.coeff 0=1)
    {A : Matrix (Fin m) (Fin m) ℤ} {x : Fin m → Space f} (t : Model (turn A) x)
    {φ : Space f →ₗ[Z] Space f} (s : Function.Bijective φ) :
    price (SG.rule N) A A (φ ∘ x) x ∈ H := by
  obtain ⟨u,e⟩ := Renewal.surjective f (φ 1)
  have w : φ=times (Renewal.red f u) := (endomorphism _).trans (by rw [e])
  rw [w] at s ⊢
  rw [value N q s t]
  exact b _ _ (of_bijective s)

theorem Bound.same {H : AddSubgroup (SG.Vector N)} (b : Bound f H) (q : f.coeff 0=1)
    {A : Matrix (Fin m) (Fin m) ℤ} {x y : Fin m → Space f}
    (t : Model (turn A) x) (h : Model (turn A) y) :
    price (SG.rule N) A A x y ∈ H := by
  obtain ⟨φ,rfl,p⟩ := Phase.transfer_names h t
  exact b.action q h p


end WilliamsSSE.Paper.Theta
end
