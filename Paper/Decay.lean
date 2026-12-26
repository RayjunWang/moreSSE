import SSE

/-! # An explicit geometric rate for the sign test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Oscillation

def rounds (n K m b : ℕ) := 2*b+3+Nat.clog 2 (n*K*m)
def samples (n K m b : ℕ) := n*K^2 * rounds n K m b
def size (K m b : ℕ) : ℝ := (K:ℝ)*m*2^b

theorem block {a : ℕ} (ha : 0 < a) : (1-(a:ℝ)⁻¹)^a ≤ (2:ℝ)⁻¹ := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have u : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ht := one_add_mul_le_pow (show (-2:ℝ) ≤ (a:ℝ)⁻¹ by
    linarith [inv_pos.mpr hp]) a
  rw [mul_inv_cancel₀ hp.ne',one_add_one_eq_two] at ht
  have w := sub_nonneg.mpr (inv_le_one_of_one_le₀ u)
  have e : (1-(a:ℝ)⁻¹)*(1+(a:ℝ)⁻¹) ≤ 1 := by
    nlinarith [sq_nonneg (a:ℝ)⁻¹]
  have r := pow_le_pow_left₀ (mul_nonneg w (by positivity)) e a
  rw [mul_pow,one_pow] at r
  rw [← one_div (2:ℝ),le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left ht (pow_nonneg w _)).trans r

theorem margin {n K m : ℕ} (hn : 0 < n) (hk : 0 < K) (hm : 0 < m) (b : ℕ) :
    (2 * size K m b) * ((n:ℝ)*2^b) < (2:ℝ)^rounds n K m b := by
  have h : (n:ℝ)*K*m ≤ 2^Nat.clog 2 (n*K*m) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1<2) (n*K*m)
  rw [rounds,pow_add,pow_add,mul_comm 2 b,pow_mul]
  unfold size
  calc
    _ = ((2:ℝ)^b)^2 * 2 * ((n:ℝ)*K*m) := by ring
    _ < ((2:ℝ)^b)^2 * 2^3 * ((n:ℝ)*K*m) := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem decay {n K m : ℕ} (hn : 0 < n) (hk : 0 < K) (hm : 0 < m) (b : ℕ) :
    (1-((n*K^2:ℕ):ℝ)⁻¹)^samples n K m b * (size K m b - -size K m b) <
      ((n:ℝ)*2^b)⁻¹ := by
  have hp := Nat.mul_pos hn (pow_pos hk 2)
  have v : (1:ℝ) ≤ (n*K^2:ℕ) := by exact_mod_cast hp
  have w := sub_nonneg.mpr (inv_le_one_of_one_le₀ v)
  have e := pow_le_pow_left₀ (pow_nonneg w _) (block hp) (rounds n K m b)
  rw [← pow_mul,inv_pow] at e
  have z : 0 < size K m b := by unfold size; positivity
  rw [sub_neg_eq_add,← two_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 2*size K m b))
  rw [← one_div ((n:ℝ)*2^b),lt_div_iff₀ (by positivity : (0:ℝ)<n*2^b),mul_assoc,
    inv_mul_lt_iff₀ (by positivity : (0:ℝ)<2^rounds n K m b),mul_one]
  exact margin hn hk hm b

end WilliamsSSE.Paper.Oscillation
end
