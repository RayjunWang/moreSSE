import Paper.CornerPrecision
import Paper.CornerStabilizer

/-! # Closing a prescribed point with a bounded inverse -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
variable {G : Type} [Finite G]

theorem close_at [I.IsTwoSided] (O : Object Λ z e) (w : Reduction Λ Ω π z h)
    (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (a : Forms.Integral Λ.toAddSubgroup o) (m : Forms.ProductBound o r)
    (c : Cover Λ o H I) (l : limited o B e) (σ : Loop O →* Equiv.Perm G) (z₁ : G)
    (p : Pair Λ z e f) (d : Cleared Λ z k p.forward p.back)
    (q : Fraction e f) (t : π p.forward=π q.forward) :
    let M := precision s r B H h (Nat.card G)
    ∃ y, Same σ z₁ p y ∧ Cleared Λ z k y.forward y.back ∧
      Rounded Λ o I e M ((gap y q).forward-e) ∧ Rounded Λ o I e M ((gap y q).back-e) := by
  intro M
  have i' := fun x => (i x).mp
  obtain ⟨v,⟨u,s₀⟩,w'⟩ := adjust_point w i' nil a m c l σ z₁ (gap_radical O p q i t)
  rw [← gap_twist v p q] at w'
  refine ⟨p.adjust v,⟨v,u,rfl⟩,?_,w'.mono ?_,?_⟩
  · exact (show 0+k=k from Nat.zero_add k) ▸ s₀.join d O.central
  · exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  let j := gap (p.adjust v) q
  have z₁ : j.back*(e+(j.forward-e))=e := by rw [add_sub_cancel,j.right]
  rw [inverse_tail w'.member.2 j.dst z₁ (w.nil _ (i' _ w'.member.1))]
  exact w'.tail_bound m h

end WilliamsSSE.Paper.Corner
end
