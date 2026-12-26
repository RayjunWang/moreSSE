import Paper.ForbiddenError

/-! # Exact weighted coefficients on the finite prefix -/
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

theorem run_weight (i : I) {l : ℕ} (hm : N ≤ m) (ml : m < N+l) :
    (s.run i l).coeff m * r^m = s.amp i := by
  rw [run,coeff_C_mul,term,if_pos hm,geom_at,if_pos (by omega),← pow_add,
    Nat.add_sub_of_le hm,mul_assoc,← mul_pow,show (2:ℝ)*r=1 by norm_num [r],one_pow,mul_one]

theorem lower (g : Data k) (i j : I) {l : ℕ} (hm : N ≤ m) (ml : m < N+l) :
    δ/4 ≤ (s.E i j+s.run i l).coeff m*r^m := by
  rw [coeff_add,add_mul,s.run_weight i hm ml]
  linarith [(s.bounds i).1,s.coeff_low g i j m]

theorem Q_good (g : Data k) (i j : I) : Hub.Good (s.Q i j:S) := by
  have hk := g.pos
  apply good (s.direct_int g i j) (by omega : 0 < N) (s.late i j)
  intro m hm
  rcases lt_or_ge m (4*N) with l|l
  · have e := s.lower g i j (l := 3*N) hm (by omega)
    have h : 0 < (s.Q i j).coeff m*r^m :=
      (by linarith [dp] : (0:ℝ) < δ/4).trans_le e
    exact nonneg_of_mul_nonneg_left h.le (pow_pos rp _)
  · rw [s.stop_Q i j m l]

theorem valid (g : Data k) : Hub.Valid (hub (z:S) s.D s.L (O k)) := by
  rw [Hub.valid_iff]
  intro i j
  rw [Matrix.sub_apply]
  cases i with
  | none =>
    cases j with
    | none =>
      rw [Matrix.one_apply_eq]
      change Hub.Good (1 - (1 - (z:S)))
      rw [sub_sub_cancel]
      exact positive_z
    | some j =>
      rw [Matrix.one_apply_ne (by simp)]
      change Hub.Good (0 - -(O k j))
      simpa only [zero_sub,neg_neg] using exits g j
  | some i =>
    cases j with
    | none =>
      rw [Matrix.one_apply_ne (by simp)]
      change Hub.Good (0 - -(s.L i))
      simpa only [zero_sub,neg_neg] using s.entries g i
    | some j =>
      have e : (1:Matrix (Option I) (Option I) S) (some i) (some j) = (1:M) i j := by
        simp [Matrix.one_apply]
      rw [e]
      change Hub.Good ((1:M) i j - s.D i j)
      rw [D_at,sub_sub_cancel]
      exact s.Q_good g i j

end Side

end WilliamsSSE.Paper.Forbidden
end
