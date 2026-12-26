import Paper.RadicalSize

/-! # The finite inverse series in adapted coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Radical
open Module
variable {R : Type} [Ring R] [Algebra ℚ R] {J : Ideal R}
  {x y : R} {c : Dual ℚ R} {a b : ℚ} {u : Rˣ} {n h : ℕ}
variable {A : Fin n → R} {f : Fin n → Dual ℚ R} {i j : Fin n}
  {U G : Type} [Group U] [Group G] [Finite G]
variable {B C T : ℕ}

omit [Algebra ℚ R] in
theorem geometric (x : R) (h : ℕ) : (1+series x h)*(1+x)=1-(-x)^(h+1) := by
  induction h with
  | zero => simp [series]
  | succ k ih =>
    rw [show 1+series x (k+1) = 1-x*(1+series x k) by
          rw [series,mul_add,mul_one,sub_eq_add_neg],
        sub_mul,one_mul,mul_assoc,ih,mul_sub,mul_one,pow_succ' (-x) (k+1),neg_mul]
    abel

omit [Algebra ℚ R] in
theorem formula (b : ∀ x ∈ J, x^h=0) (p : Principal J (u:R)) :
    (↑u⁻¹:R)-1 = series ((u:R)-1) h := by
  have w := geometric ((u:R)-1) h
  rw [pow_succ,b _ (J.neg_mem p),zero_mul,sub_zero,show 1+((u:R)-1) = (u:R) by abel] at w
  have t := congrArg (· * (↑u⁻¹:R)) w
  rw [mul_assoc,Units.mul_inv,mul_one,one_mul] at t
  rw [← t]
  abel

theorem inverse_bound (t : Chart J A f) (q : Table f A T) (b : ∀ x ∈ J, x^h=0)
    (p : Principal J (u:R)) (w : Bound f ((u:R)-1) B) :
    Bound f ((↑u⁻¹:R)-1) (height n B T h) := by
  rw [formula b p]
  exact series_bound t q p w h

theorem reduce_pair (t : Triangular J A f) (q : Table f A T)
    (b : ∀ y ∈ J, y^h=0) (Λ : Subring R) (a : ∀ i, A i ∈ Λ)
    (φ : Λˣ →* G) (p : Principal J (u:R)) :
    ∃ v : Λˣ, φ v=1 ∧
      let w := embed Λ v * u
      Principal J (w:R) ∧ Principal J (↑w⁻¹:R) ∧
      Bound f ((w:R)-1) (Nat.card G) ∧
      Bound f ((↑w⁻¹:R)-1) (height n (Nat.card G) T h) := by
  obtain ⟨v,g,i,y⟩ := integral t p b Λ a φ
  have e : Principal J ((embed Λ v * u : Rˣ):R) := i
  exact ⟨v,g,e,e.inv,y,inverse_bound t.toChart q b e y⟩

end WilliamsSSE.Paper.Radical
end
