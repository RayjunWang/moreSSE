import Paper.ForbiddenPrefix

/-! # Leading vectors and the common low part -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}
open Matrix
local notation "I" => Fin 3
local notation "M" => Matrix I I S
local notation "PM" => Matrix I I P
local notation "G" => (Matrix I I S)ˣ
local notation "W" => I → S
local notation "V" => I → ℝ
local notation "N" => (2*k)

namespace Side
variable (s : Side k)

theorem eval_z : z.eval r = 1 := by simp [z,series,r]

theorem L_val : leading 1 r s.L = s.x := by
  ext i
  simp only [leading,one_smul,look,L,ev_poly]
  simp [A,eval_z]

theorem O_val (k : ℕ) : leading 1 r (O k) = fun _ => β := by
  ext i
  simp only [leading,one_smul,look,O,ev_poly]
  simp [B,eval_z]

theorem ratios : Ratio b (leading 1 r s.L) := by
  rw [s.L_val]
  refine ⟨bp.le,s.xpos,?_⟩
  intro i j
  unfold x
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left ((s.hi i).trans (by
    have t := mul_le_mul_of_nonneg_left (s.lo j) bp.le
    apply le_trans _ t
    norm_num [b])) btp.le

theorem small_product (i j : I) :
    |leading 1 r s.L i * leading 1 r (O k) j| ≤ topError b θ := by
  rw [s.L_val,O_val,s.amplitude,abs_of_pos
    (lt_of_lt_of_le (half_pos dp) (s.bounds i).1)]
  exact (s.bounds i).2.trans top

theorem large_product (g : Data k) (i j : I) :
    lowMargin b θ + (r/R)^(32*N)*topError b θ ≤
      leading 1 r s.L i * leading 1 r (O k) j := by
  rw [L_val,O_val,amplitude]
  exact g.gap.trans (s.bounds i).1

theorem start_zero : start (0:W) = 1 := by
  ext i j
  simp [start,diagonal_apply,Matrix.one_apply]

theorem vanishing : Vanish N (s.D-start (0:W)) := by
  rw [start_zero]
  intro i j
  rw [Matrix.sub_apply,s.D_at,sub_right_comm,sub_self,zero_sub]
  exact (s.late i j).neg

end Side

end WilliamsSSE.Paper.Forbidden
end
