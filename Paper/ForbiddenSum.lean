import Paper.ForbiddenWindow

/-! # Finite geometric sums and the two scales -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h x y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}

def series (x : ℝ) : P := C x * X
def z : P := series 2
def d : P := 1 - z
def geom (α : ℝ) (n : ℕ) : P :=
  ∑ i ∈ Finset.range n, series α ^ i

theorem series_pow (x : ℝ) (n : ℕ) :
    series x ^ n = C (x^n) * X^n := by rw [series,mul_pow,map_pow]

theorem geom_mul (x : ℝ) (m : ℕ) :
    (1 - series x)*geom x m = 1 - series x ^ m := by
  have e := geom_sum_mul (series x) m
  unfold geom
  linear_combination -e

theorem geom_d (m : ℕ) : d * geom 2 m = 1-z^m := geom_mul 2 m
theorem close (n : ℕ) : C (r^n) * z^n = X^n := by
  rw [z,series_pow,← mul_assoc,← map_mul,← mul_pow,
    show r*2=1 by norm_num [r],one_pow,map_one,one_mul]

theorem z_pow (n : ℕ) : z^n = C (2^n) * X^n := series_pow 2 n

theorem geom_at (x : ℝ) (m n : ℕ) :
    (geom x m).coeff n = if n < m then x^n else 0 := by
  simp only [geom,Polynomial.finsetSum_coeff,series_pow,coeff_C_mul_X_pow]
  simp

theorem one_minus : (d:S) = divisor r := by
  rw [d,Polynomial.coe_sub,Polynomial.coe_one,z,series,Polynomial.coe_mul,
    Polynomial.coe_C,Polynomial.coe_X,divisor,show r⁻¹=2 by norm_num [r]]

theorem div_eq (x : ℝ) : ((1-series x⁻¹:P):S) = divisor x := by
  simp [series,divisor]

theorem inverse_prefix (j : ℕ) : PrefixInverse (z:S) j (geom 2 j) := by
  have h : 1 - d * geom 2 j = z^j := by rw [geom_d,sub_sub_cancel]
  apply_fun (fun p : P => (p:S)) at h
  simp only [d,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul] at h
  unfold PrefixInverse
  rw [h,z_pow,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,mul_comm]
  exact (Deep.xpow j).mul_right _

end WilliamsSSE.Paper.Forbidden
end
