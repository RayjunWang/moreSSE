import Paper.CornerAtomSize
import Paper.CornerMixture
import Paper.CornerExposure

/-! # Every vertex gives a small invertible factor with positive sign -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

variable {S : Type} [AddCommGroup S] {σ : F → S}

def Atom (Λ : Subring E) (o : Basis (Fin s) ℚ E) (e : E) (ℓ : ℕ) (χ : E → S) (x : E) :=
  ∃ p : Fraction e e, Small Λ o ℓ χ p ∧ p.forward = x

theorem Box.atom (O : Object Λ z e) (w : Reduction Λ Ω π z h)
    (i : ∀ x ∈ I, π x = 0) (m : Forms.ProductBound o r)
    (b : limited o B e) (l : Forms.Fits (B+ceiling s r H h) L)
    (u : σ (π e) = 0) (p : Box Λ o I e H x) :
    Atom Λ o e L (σ ∘ π) (e+x) := by
  have j := i x p.1.1
  obtain ⟨v,q,g⟩ := w.principal O p.1.2 j (At.integral p.2.1)
  simp only [Cleared,mul_zero,pow_zero,one_mul] at g
  have t : v.val.forward=e+x := sub_eq_iff_eq_add'.mp q
  have d : v.val.back=e+tail x h := by
    apply sub_eq_iff_eq_add'.mp
    exact inverse_tail p.1.2 v.val.dst (by rw [← t,v.val.right]) (w.nil _ j)
  refine ⟨v.val.forget,⟨?_,?_,?_⟩,t⟩
  · change σ (π v.val.forward)=0
    rw [t,map_add,j,add_zero,u]
  · have y : H ≤ ceiling s r H h := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have hw : limited o (B+ceiling s r H h) v.val.forward := by
      rw [t]
      exact b.add (p.2.2.mono y)
    exact Den.single g.1 hw l
  · have hw : limited o (B+ceiling s r H h) v.val.back := by
      rw [d]
      exact b.add (p.2.2.tail m h)
    exact Den.single g.2 hw l

theorem Rounded.atoms (O : Object Λ z e) (w : Reduction Λ Ω π z h)
    (i : ∀ x ∈ I, π x = 0) (m : Forms.ProductBound o r)
    (b : limited o B e) (l : Forms.Fits (B+ceiling s r H h) L)
    (u : σ (π e) = 0) (p : Rounded Λ o I e H (x-e)) :
    Mixture (Atom Λ o e L (σ ∘ π)) x := by
  simpa only [add_sub_cancel] using p.translate (e:=e)
    (fun _ t => Box.atom O w i m b l u t)

end WilliamsSSE.Paper.Corner
end
