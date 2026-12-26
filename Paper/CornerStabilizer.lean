import Paper.CornerInvisible
import Paper.CornerReturns

/-! # Integral corrections fixing one point of a finite action -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
variable {W : Type} [Finite W] {σ : Loop O →* Equiv.Perm W} {a : W}

def fixing (σ : Loop O →* Equiv.Perm W) (a : W) : Subgroup (Loop O) where
  carrier := {v | σ v a=a ∧ Cleared Λ z 0 v.val.forward v.val.back}
  one_mem' := by
    refine ⟨by rw [map_one];rfl,?_⟩
    change Cleared Λ z 0 e e
    simpa [Cleared] using O.mem
  mul_mem' := by
    rintro u v ⟨p,h⟩ ⟨q,g⟩
    exact ⟨by rw [map_mul,Equiv.Perm.mul_apply,q,p],g.join h O.central⟩
  inv_mem' := by
    rintro u ⟨p,h⟩
    exact ⟨by rw [map_inv];exact (Equiv.symm_apply_eq _).mpr p.symm,h.2,h.1⟩

omit [Algebra ℚ E] in
theorem fixing_power (σ : Loop O →* Equiv.Perm W) (a : W) (v : Loop O)
    (h : Cleared Λ z 0 v.val.forward v.val.back) :
    ∃ j, 0<j ∧ j≤Nat.card W ∧ v^j ∈ fixing σ a := by
  obtain ⟨j,p,q,t⟩ := recurrence (σ v) a
  refine ⟨j,p,q,by rw [map_pow];exact t,?_⟩
  clear p q t
  induction j with
  | zero =>
    rw [pow_zero];exact (show σ (1:Loop O) a=a ∧ _ from (fixing σ a).one_mem).2
  | succ j ih => rw [pow_succ];exact h.join ih O.central

theorem adjust_point [I.IsTwoSided] (w : Reduction Λ Ω π z h)
    (i : ∀ x ∈ I, π x = 0) (q : I^h=⊥)
    (a : Forms.Integral Λ.toAddSubgroup o) (m : Forms.ProductBound o r)
    (c : Cover Λ o H I) (l : limited o B e) (σ : Loop O →* Equiv.Perm W) (z₁ : W)
    (p : x ∈ partOf I e) : ∃ u ∈ fixing σ z₁,
      Rounded Λ o I e (total s r B H h (Nat.card W)) (twist u x) := by
  have t : Steps Λ o I e (fixing σ z₁) (s*(Nat.card W*cap s r B H h)) h :=
    fun _ pn kh _ r => return_level w i a m c l (fixing_power σ z₁) pn kh r
  exact descend_all p t w.pos q

end WilliamsSSE.Paper.Corner
end
