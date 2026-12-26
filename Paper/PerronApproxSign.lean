import Paper.PerronApproxDet

/-! # Exact zero and sign tests after a prescribed number of comparisons -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}

def threshold (d D m : ℕ) := reciprocal d m * (2 * D * m)

def isPositive (h D e m : ℕ) (u : ℤ) : Bool :=
  decide ((D:ℤ)*m*h^e < u*h)

theorem re_decode (u : ℤ) (h e : ℕ) : (decode u h e).re = (u:ℝ)/h^e := by
  have c : decode u h e = ((u:ℝ)/h^e:ℝ) := by simp [decode]
  rw [c,Complex.ofReal_re]

theorem Approx.re_error (p : Approx x h D z u e m) :
    |(u:ℝ)/h^e - z.re| * h ≤ (D:ℝ)*m := by
  rw [← re_decode,← Complex.sub_re]
  exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)).trans p.error

theorem Approx.positive_gap (p : Approx x h D z u e m) (a : x ≠ 0)
    (b : threshold (Fintype.card I) D m < h) (c : 0 < z.re) :
    2 * (D:ℝ) * m < z.re * h := by
  have s := p.alg.low a (by intro g; rw [g,Complex.zero_re] at c;exact lt_irrefl _ c)
  have f : ‖z‖ = z.re := by
    have g : z = z.re := Complex.ext (by simp) (by simp [p.real])
    conv => lhs; rw [g,Complex.norm_real,Real.norm_eq_abs,abs_of_pos c]
  rw [f] at s
  let r := reciprocal (Fintype.card I) m
  have t : (r:ℝ) * (2 * D * m) < h := by exact_mod_cast b
  have g : (h:ℝ) ≤ r * (z.re * h) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) h)
  exact lt_of_mul_lt_mul_left (t.trans_le g) (Nat.cast_nonneg _)

theorem Approx.positive (p : Approx x h D z u e m) (a : x ≠ 0)
    (b : threshold (Fintype.card I) D m < h) :
    isPositive h D e m u = true ↔ 0 < z.re := by
  have f : 0 < (h:ℝ) := by exact_mod_cast p.pos
  have s : isPositive h D e m u = true ↔ (D:ℝ)*m < (u:ℝ)/h^e*h := by
    rw [isPositive,decide_eq_true_eq,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    norm_cast
  rw [s]
  have g := p.re_error
  rw [← abs_of_pos f,← abs_mul,sub_mul] at g
  rw [abs_of_pos f,abs_le] at g
  constructor
  · intro j
    exact pos_of_mul_pos_left (by linarith [g.2] : 0 < z.re*h) f.le
  intro j
  linarith [p.positive_gap a b j,g.1]

def nonzero (h D e m : ℕ) (u : ℤ) : Bool :=
  isPositive h D e m u || isPositive h D e m (-u)

theorem Approx.nonzero_iff (p : Approx x h D z u e m) (a : x ≠ 0)
    (b : threshold (Fintype.card I) D m < h) :
    nonzero h D e m u = true ↔ z ≠ 0 := by
  rw [nonzero,Bool.or_eq_true,p.positive a b,p.neg.positive a b,Complex.neg_re,neg_pos]
  simp only [ne_eq,Complex.ext_iff,p.real,Complex.zero_re,Complex.zero_im,and_true]
  constructor
  · rintro (g|g) <;> linarith
  intro g
  exact (lt_or_gt_of_ne g).symm

end WilliamsSSE.Paper.PerronTest
end
