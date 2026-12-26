import Paper.ResidueAddition

/-! # Repeated addition and its quadratic error -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

def copies (x y : R) : ℕ → R
  | 0 => 0
  | k+1 => plus y (copies x y k) x

theorem copies_digit (g : Permitted h x y) (k : ℕ) :
    Permitted h (copies x y k) y ∧ digit h (copies x y k) y = k • digit h x y := by
  induction k with
  | zero => simp [copies,Permitted,digit_zero]
  | succ k ih =>
    rw [copies,digit_plus ih.1 g,ih.2,succ_nsmul]
    exact ⟨ih.1.addition g,rfl⟩

theorem quadratic (x y : R) (k : ℕ) :
    ∃ u, copies x y k = (k:R)*x + x^2*y*u := by
  induction k with
  | zero => exact ⟨0,by simp [copies]⟩
  | succ k ih =>
    obtain ⟨u,w⟩ := ih
    refine ⟨u-k-x*y*u,?_⟩
    rw [copies,plus,w,Nat.cast_succ]
    ring

theorem error (x y : R) (p s : ℕ) :
    ∃ u, (p:R)^(s+2)*x - copies ((p:R)^(s+1)*x) y p = (p:R)^(s+2)*(u*x^2*y) := by
  obtain ⟨u,w⟩ := quadratic ((p:R)^(s+1)*x) y p
  refine ⟨-(p:R)^s*u,?_⟩
  rw [w,pow_succ,pow_succ]
  ring

theorem smaller (w : (x*y)^(k+2)=0) (u : RingAt N) : (u*x^2*y*y)^(k+1) = 0 := by
  rw [show u*x^2*y*y = u*(x*y)^2 by ring,mul_pow,← pow_mul,
    pow_eq_zero_of_le (show k+2 ≤ 2*(k+1) by omega) w,mul_zero]

theorem correct (g : Permitted h x y) (p s : ℕ) :
    ∃ u, digit h ((p:RingAt N)^(s+2)*x) y =
      p • digit h ((p:RingAt N)^(s+1)*x) y +
        digit h ((p:RingAt N)^(s+2)*(u*x^2*y)) y := by
  obtain ⟨v,e⟩ := error x y p s
  let z := copies ((p:RingAt N)^(s+1)*x) y p
  obtain ⟨w,f⟩ := copies_digit (g.mul ((p:RingAt N)^(s+1))) p
  have q := digit_difference w (g.mul ((p:RingAt N)^(s+2)))
  rw [e,show inv z y * ((p:RingAt N)^(s+2)*(v*x^2*y)) =
    (p:RingAt N)^(s+2)*((inv z y*v)*x^2*y) by ring,f] at q
  exact ⟨_,(sub_eq_iff_eq_add'.mp q)⟩

end WilliamsSSE.Paper.Residues
end
