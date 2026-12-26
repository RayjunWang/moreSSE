import Paper.ForbiddenConclusion

/-! # Uniform lower bounds on the full infinite returns -/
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
open Side
variable {w : Rounding.S}

theorem inverse_coeff (e : (1-(z:S))*w = 1) (n : ℕ) : PowerSeries.coeff n w = 2^n := by
  have u := (inverse_prefix (n+1)).deep e n (Nat.lt_succ_self n)
  rwa [map_sub,coeff_coe,geom_at,if_pos (Nat.lt_succ_self n),sub_eq_zero] at u

theorem all (s : Side k) (g : Data k) (e : (1-(z:S))*w = 1)
    (i j : I) (hn : N ≤ n) :
    δ/4 ≤ PowerSeries.coeff n (returns s w i j) * r^n ∧
    (4*N ≤ n → PowerSeries.coeff n (returns s w i j) * r^n = s.amp i) := by
  have eq : PowerSeries.coeff n (returns s w i j) * r^n =
      (s.Q i j + geom 2 (n+1) * (s.A i * B k)).coeff n * r^n := by
    change rtn r (schur w s.D s.L (O k)) i j n = _
    rw [(inverse_prefix (n+1)).equal e _ _ _ (Nat.lt_succ_self n),rtn,wt,← coeff_coe]
    congr 2
    simp only [schur,Matrix.sub_apply,D_at,Matrix.smul_apply,smul_eq_mul,
      vecMulVec_apply,L,O,Polynomial.coe_add,Polynomial.coe_mul]
    ring
  rw [eq]
  constructor
  · rw [s.expanded]
    exact s.lower g i j hn (by omega)
  · exact fun h => s.full_weight i j _ _ h (by omega)

theorem denominator (g : Data k) (i : I) :
    ∃ y : ℤ, (y:ℝ) = 2^(4*k+256) * (target g).x i := by
  have fp (n : ℕ) (le : n ≤ 4*k) : ∃ y : ℤ, (y:ℝ) = 2^(4*k+256)*(β*r^n) := by
    refine ⟨2^(4*k-n),?_⟩
    have e : 4*k+256 = (4*k-n)+(256+n) := by omega
    rw [β,← pow_add,e,pow_add,mul_assoc,← mul_pow,show (2:ℝ)*r=1 by norm_num [r],
      one_pow,mul_one]
    norm_cast
  obtain ⟨a,ha⟩ := fp 0 (by omega)
  rw [pow_zero,mul_one] at ha
  obtain ⟨b,hb⟩ := fp (2*k) (by omega)
  obtain ⟨c,hc⟩ := fp (3*k) (by omega)
  obtain ⟨d,hd⟩ := fp (4*k) (by omega)
  change ∃ y : ℤ, (y:ℝ) = 2^(4*k+256) * (β*rowValue k i)
  fin_cases i
  · refine ⟨a+b+d+c,?_⟩
    change _ = _ * (β*(1+r^(2*k)+r^(4*k)+r^(3*k)))
    rw [Int.cast_add,Int.cast_add,Int.cast_add,ha,hb,hc,hd]
    ring
  · refine ⟨a-b-c,?_⟩
    change _ = _ * (β*(1-r^(2*k)-r^(3*k)))
    rw [Int.cast_sub,Int.cast_sub,ha,hb,hc]
    ring
  · exact ⟨a,by simpa [rowValue] using ha⟩

end WilliamsSSE.Paper.Forbidden
end
