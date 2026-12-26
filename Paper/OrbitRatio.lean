import Paper.OrbitDeterminant

/-! # Two-sided magnitude bounds for quotients on a common eigenline -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
variable {A B : ℕ} {q t : ℂ}

def size (n m : ℕ) := reciprocal n m * radius n m

theorem Rep.quotient (p : Rep x q m) (g : Rep x (q*a) m) (q' : q ≠ 0) (s : x ≠ 0) :
    ‖a‖ ≤ size (Fintype.card I) m := by
  have h := mul_le_mul_of_nonneg_right (p.low s q') (norm_nonneg a)
  rw [one_mul,mul_assoc,← norm_mul] at h
  rw [size,Nat.cast_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (g.high s) (by positivity))

theorem Rep.quotient_low (p : Rep x q m) (g : Rep x (q*a) m) (w : q*a ≠ 0) (s : x ≠ 0) :
    1 ≤ size (Fintype.card I) m * ‖a‖ := by
  have j := g.low s w
  rw [norm_mul,← mul_assoc] at j
  rw [size,Nat.cast_mul]
  exact j.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (p.high s) (by positivity)) (norm_nonneg a))

theorem ratio_low (p : Rep x q m) (g : Rep x t m) (s : x ≠ 0) (w : t/q ≠ 0) :
    1 ≤ size (Fintype.card I) m * ‖t/q‖ := by
  have u : q ≠ 0 := by intro h;simp [h] at w
  have j : q*(t/q) = t := by rw [mul_div_cancel₀ _ u]
  exact p.quotient_low (by rw [j];exact g) (mul_ne_zero u w) s

theorem size_pos (n m : ℕ) : 0 < size n m := by unfold size reciprocal radius; positivity

theorem detCost_mono (h : k ≤ n) (w : 1 ≤ d*m) : detCost d k m ≤ detCost d n m :=
  Nat.mul_le_mul (Nat.factorial_le h) (Nat.pow_le_pow_right w h)

theorem pow_le_cost (d n m : ℕ) : (d*m)^n ≤ detCost d n m :=
  Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)

theorem detCost_uniform (h : k ≤ n) (w : 1 ≤ d*m) :
    (d*m)^k ≤ detCost d n m :=
  (pow_le_cost d _ _).trans (detCost_mono h w)

end WilliamsSSE.Paper.Orbit
end
