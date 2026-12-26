import Paper.CornerAtClose

/-! # A correcting unit fixing a point and integral in both directions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

variable {G : Type} [Finite G]

theorem close_integral [I.IsTwoSided] (O : Object Λ z e) (w : Reduction Λ Ω π z h)
    (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (a : Forms.Integral Λ.toAddSubgroup o) (m : Forms.ProductBound o r)
    (c : Cover Λ o H I) (l : limited o B e) (σ : Loop O →* Equiv.Perm G) (z₁ : G)
    (p : Pair Λ z e f) (q : Fraction e f) (t : π p.forward=π q.forward) :
    let M := precision s r B H h (Nat.card G)
    ∃ v ∈ fixing σ z₁, Rounded Λ o I e M ((gap (p.adjust v) q).forward-e) ∧
      Rounded Λ o I e M ((gap (p.adjust v) q).back-e) := by
  intro M
  have i' := fun x => (i x).mp
  obtain ⟨v,u,b⟩ := adjust_point w i' nil a m c l σ z₁ (gap_radical O p q i t)
  rw [← gap_twist v p q] at b
  refine ⟨v,u,b.mono (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)),?_⟩
  let d := gap (p.adjust v) q
  have r : d.back*(e+(d.forward-e))=e := by rw [add_sub_cancel,d.right]
  rw [inverse_tail b.member.2 d.dst r (w.nil _ (i' _ b.member.1))]
  exact b.tail_bound m h

omit [Algebra ℚ E] [Finite G] in
theorem integral_fix {σ : Loop O →* Equiv.Perm G} {a : G} (p : v ∈ fixing σ a) :
    σ v a = a ∧ v.val.forward ∈ Λ ∧ v.val.back ∈ Λ := by
  have u : σ v a=a ∧ Cleared Λ z 0 v.val.forward v.val.back := p
  simpa [Cleared] using u

end WilliamsSSE.Paper.Corner
end
