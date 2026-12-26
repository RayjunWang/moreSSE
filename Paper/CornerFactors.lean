import Paper.CornerPositive

/-! # Products of fractions with a common bit bound on each numerator and denominator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
variable {a b d ℓ α β γ : ℕ}

theorem limited.mono (h : limited o H x) (a : H≤B) : limited o B x :=
  fun i => (h i).trans (by exact_mod_cast a)

theorem limited.scale (t : limited o H x) {m : ℤ} (p : m.natAbs≤B) :
    limited o (B*H) ((m:ℚ) • x) := by
  intro i
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,abs_mul,Nat.cast_mul]
  refine mul_le_mul ?_ (t i) (abs_nonneg _) (by positivity)
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast p

theorem Den.single (a : x ∈ Λ) (b : limited o H x) (p : Forms.Fits H α) :
    Den Λ o α α x := by
  refine ⟨1,one_ne_zero,Nat.one_le_pow _ _ (by decide),?_,?_⟩
  · simpa using a
  simpa using b.mono p

theorem Den.mul (m : Forms.ProductBound o r) (u : Forms.Fits r α)
    (p : Den Λ o a a x) (q : Den Λ o b b y) :
    Den Λ o (mulBits s α a b) (mulBits s α a b) (x*y) := by
  obtain ⟨i,hi,e,v,t⟩ := p
  obtain ⟨j,hj,f,w,l⟩ := q
  have g : a+b ≤ mulBits s α a b := by unfold mulBits;omega
  refine ⟨i*j,mul_ne_zero hi hj,?_,?_⟩
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul e f).trans (by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) g)
  rw [Int.cast_mul,← smul_smul,← mul_smul_comm,← smul_mul_assoc]
  exact ⟨Λ.mul_mem v w,(mul_size m t l).mono
    (mul_bits s u (show Forms.Fits (2^a) a from le_rfl) (show Forms.Fits (2^b) b from le_rfl))⟩

end WilliamsSSE.Paper.Corner
end
