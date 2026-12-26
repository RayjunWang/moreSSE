import Paper.CornerDescent

/-! # Integral corrections inside the kernel of a finite comparison -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
variable {G : Type} [Group G] [Finite G] {σ : Loop O →* G}

def invisible (σ : Loop O →* G) : Subgroup (Loop O) where
  carrier := {v | σ v=1 ∧ Cleared Λ z 0 v.val.forward v.val.back}
  one_mem' := by
    refine ⟨map_one _,?_⟩
    change Cleared Λ z 0 e e
    simpa [Cleared] using O.mem
  mul_mem' := by
    rintro u v ⟨p,h⟩ ⟨q,g⟩
    exact ⟨by rw [map_mul,p,q,mul_one],g.join h O.central⟩
  inv_mem' := by
    rintro u ⟨p,h⟩
    exact ⟨by rw [map_inv,p,inv_one],h.2,h.1⟩

omit [Algebra ℚ E] [Finite G] in
theorem invisible_power (σ : Loop O →* G) (v : Loop O)
    (h : Cleared Λ z 0 v.val.forward v.val.back) :
    v^(Nat.card G) ∈ invisible σ := by
  refine ⟨by rw [map_pow,pow_card_eq_one'],?_⟩
  suffices ∀ k : ℕ, Cleared Λ z 0 (v^k).val.forward (v^k).val.back from this _
  intro k
  induction k with
  | zero => rw [pow_zero]; exact (show σ (1:Loop O)=1 ∧ _ from (invisible σ).one_mem).2
  | succ k ih =>
    rw [pow_succ]
    exact h.join ih O.central

def total (s r B H h n : ℕ) := h*(s*(n*cap s r B H h))

theorem adjust_deviation [I.IsTwoSided] (w : Reduction Λ Ω π z h)
    (i : ∀ x ∈ I, π x = 0) (q : I^h=⊥)
    (a : Forms.Integral Λ.toAddSubgroup o) (m : Forms.ProductBound o r)
    (c : Cover Λ o H I) (l : limited o B e) (σ : Loop O →* G)
    (p : x ∈ partOf I e) : ∃ u ∈ invisible σ,
      Rounded Λ o I e (total s r B H h (Nat.card G)) (twist u x) := by
  have t : Steps Λ o I e (invisible σ) (s*(Nat.card G*cap s r B H h)) h :=
    fun _ pn kh _ r => rounded_level w i a m c l Nat.card_pos (invisible_power σ) pn kh r
  exact descend_all p t w.pos q

end WilliamsSSE.Paper.Corner
end
