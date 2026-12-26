import Paper.OrbitTensor

/-! # A root strictly inside the Perron circle has an effective gap -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
variable {s t R C K : ℝ}

def gapCost (d k m : ℕ) := reciprocal ((d*d)*(k*k)) (m*m+m*m)
def smallCost (d k m : ℕ) := 4 * gapCost d k m * (radius d m)^2

theorem Rep.gap (p : Rep x a m) (q : Rep u b m)
    (h : x ≠ 0) (w : u ≠ 0) (e : ‖b‖ < ‖a‖) :
    1 ≤ gapCost (Fintype.card I) (Fintype.card J) m * (‖a‖^2-‖b‖^2) := by
  have z := pair_ne_zero (pair_ne_zero (star_ne_zero.mpr h) h)
    (pair_ne_zero (star_ne_zero.mpr w) w)
  have g : 0 < ‖a‖^2-‖b‖^2 := sub_pos.mpr (pow_lt_pow_left₀ e (norm_nonneg _) (by decide))
  have y := (p.distance q).low z (by exact_mod_cast g.ne')
  simp only [Fintype.card_prod,Complex.norm_real,Real.norm_eq_abs,abs_of_pos g] at y
  exact y

theorem ratio_gap (s' : 0 ≤ s) (h : s < t) (w : t ≤ R) (c : 0 ≤ C)
    (p : 1 ≤ C*(t^2-s^2)) (u : 4*C*R^2 ≤ K) : K * (s/t) ≤ K-2 := by
  have v := s'.trans_lt h
  have j : t^2-s^2 ≤ 2*t*(t-s) := by linarith only [sq_nonneg (t-s)]
  have g := p.trans (mul_le_mul_of_nonneg_left j c)
  have o : 4*C*t^2 ≤ K := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ v.le w _) (by positivity)) u
  rw [← mul_div_assoc,div_le_iff₀ v]
  linarith only [mul_le_mul_of_nonneg_right o (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right g v.le]

theorem Rep.contract (p : Rep x a m) (q : Rep u b m)
    (h : x ≠ 0) (w : u ≠ 0) (e : ‖b‖ < ‖a‖)
    (k : smallCost (Fintype.card I) (Fintype.card J) m ≤ n) :
    (n:ℝ) * ‖b/a‖ ≤ n-2 := by
  have j : ((smallCost (Fintype.card I) (Fintype.card J) m):ℝ) ≤ n := Nat.cast_le.mpr k
  simp only [smallCost,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at j
  rw [norm_div]
  exact ratio_gap (norm_nonneg _) e (p.high h) (by positivity) (p.gap q h w e) j

end WilliamsSSE.Paper.Orbit
end
