import Paper.TrackingRegime

/-! # Parameters in the three-mark example -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h x y : ℝ}

def r : ℝ := 1 / 2
def b : ℝ := 2^16
def R : ℝ := r * (1 + 1/b)
def β : ℝ := r^256
def δ : ℝ := r^512
def θ : ℝ := δ / b^4
def depth : ℕ := 2^15

theorem rp : 0 < r := by norm_num [r]
theorem rlt : r < 1 := by norm_num [r]
theorem hrR : r < R := by norm_num [R,r,b]
theorem Rlt : R < 1 := by norm_num [R,r,b]
theorem Rp : 0 < R := rp.trans hrR
theorem bp : 0 < b := by norm_num [b]
theorem dp : 0 < δ := pow_pos rp _
theorem btp : 0 < β := pow_pos rp _
theorem square : β * β = δ := by rw [β,δ,← pow_add]
theorem margin : topError b θ = b*δ := by
  unfold topError θ
  have hb := bp
  field_simp

theorem small : lowMargin b θ = δ/b := by
  unfold lowMargin θ
  have hb := bp
  field_simp

theorem dp_upper : δ ≤ r^32 := pow_le_pow_of_le_one rp.le rlt.le (by decide : 32 ≤ 512)

theorem root_slack : 9 * b * δ ≤ 1/2 := by
  exact (mul_le_mul_of_nonneg_left dp_upper (by have := bp; positivity)).trans
    (by norm_num [r,b])

theorem er_slack (hk : 512 ≤ k) :
    (9 + 162*b*δ)*r^(2*k) < δ/4 := by
  have l : r^(2*k) ≤ δ * r^8 := by
    rw [δ,← pow_add]
    exact pow_le_pow_of_le_one rp.le rlt.le (by omega)
  have e : 9 + 162*b*δ ≤ 18 := by linarith [root_slack]
  calc
    _ ≤ 18*(δ*r^8) := mul_le_mul e l (pow_nonneg rp.le _) (by norm_num)
    _ < δ/4 := by unfold r; linarith [dp]

theorem at_least : 512 ≤ depth := by decide
theorem match_b : ((2*depth:ℕ):ℝ) = b := by norm_num [depth,b]

end WilliamsSSE.Paper.Forbidden
end
