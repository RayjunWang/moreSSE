import Paper.CentralNegative

/-! # At most one real root of the septic in each of three intervals -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Polynomial
variable {n d : ℕ} {g : Fin n → ℤ} {R : Type} [CommRing R] {z : R}
variable {x y : ℝ}

namespace Model7

theorem difference (p : 0 ≤ x) (q : y ≤ 1) (e : x ≤ y) (m : ℕ) :
    y^m-x^m ≤ m*(y-x) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have f := mul_le_mul_of_nonneg_right (pow_le_one₀ (p.trans e) q (n := k)) (sub_nonneg.mpr e)
    have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p e k) (sub_nonneg.mpr (e.trans q))
    push_cast
    rw [pow_succ,pow_succ]
    linarith only [f,w,ih]

theorem small_le (a : Relation g7 x) (b : Relation g7 y) (p : 0 ≤ x) (q : y ≤ 1) : y ≤ x := by
  by_contra! e
  have t := difference p q e.le 7
  norm_num at t
  linarith only [e,t,(relation _).mp a,(relation _).mp b,pow_le_pow_left₀ p e.le 2,
    pow_le_pow_left₀ p e.le 3,pow_le_pow_left₀ p e.le 4]

theorem large_normal (p : 0 < x) (a : Relation g7 x) :
    x^3 + (x⁻¹)^4 = 23+28*x⁻¹+33*(x⁻¹)^2+17*(x⁻¹)^3 := by
  field_simp
  linear_combination (relation _).mp a

theorem large_le (a : Relation g7 x) (b : Relation g7 y) (p : 1 < x) : y ≤ x := by
  by_contra! e
  have t := zero_lt_one.trans p
  have u := (inv_pos.mpr (t.trans e)).le
  have w := (inv_lt_inv₀ (t.trans e) t).mpr e
  have f := difference u (inv_le_one_of_one_le₀ p.le) w.le 4
  rw [show (↑(4:ℕ):ℝ)=4 by norm_num] at f
  linarith only [large_normal t a,large_normal (t.trans e) b,f,w,pow_le_pow_left₀ u w.le 2,
    pow_le_pow_left₀ u w.le 3,pow_le_pow_left₀ t.le e.le 3]

theorem rank_bound : Profile g7 4 := by
  apply profile (m := 3) (by decide) (by exact ⟨3,rfl⟩) (by decide) irreducible
  refine ⟨fun t => if t < 0 then 0 else if t ≤ 1 then 1 else 2,?_⟩
  intro x y a b e
  dsimp only at e
  split_ifs at e with p q r s t u
  all_goals try exact absurd e (by decide)
  · exact le_antisymm (negative_le b a p) (negative_le a b q)
  · exact le_antisymm (small_le b a (by linarith) (by linarith))
      (small_le a b (by linarith) (by linarith))
  · exact le_antisymm (large_le b a (by linarith)) (large_le a b (by linarith))

end Model7

end WilliamsSSE.Paper.Central
end

