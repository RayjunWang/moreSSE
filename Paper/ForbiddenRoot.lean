import Paper.ForbiddenIdentity

/-! # Existence and uniqueness of the positive root -/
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

def χ (k : ℕ) : P := d - C (3*δ)*z^(2*k)

structure AtRoot (k : ℕ) (h : ℝ) : Prop where
  pos : 0 < h
  le : h < r
  eq : 1-2*h = 3*δ*(2*h)^(2*k)

theorem char_eval (k : ℕ) (h : ℝ) :
    (χ k).eval h = 1-2*h-3*δ*(2*h)^(2*k) := by
  simp [χ,d,z,series]

theorem AtRoot.zero (e : AtRoot k h) : (χ k).eval h = 0 := by
  rw [char_eval,e.eq,sub_self]

theorem AtRoot.unique (e : AtRoot k h) (ha : 0 < a) (u : (χ k).eval a = 0) : a = h := by
  rw [char_eval] at u
  have e₀ := e.pos
  have d := dp
  have t (l v : ℝ) (p : 0 < l) (q : l ≤ v) :
      3*δ*(2*l)^N ≤ 3*δ*(2*v)^N :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 2*l ≤ 2*v) _) (by positivity)
  rcases lt_trichotomy a h with l|l|l
  · linarith [t a h ha l.le,e.eq]
  · exact l
  · linarith [t h a e₀ l.le,e.eq]

theorem root (g : Data k) : ∃ h, AtRoot k h := by
  let f : ℝ → ℝ := fun t => 1-2*t-3*δ*(2*t)^N
  have hf : Continuous f := by unfold f; fun_prop
  have a : f r < 0 := by
    dsimp [f]
    rw [show 2*r=1 by norm_num [r],one_pow]
    linarith [dp]
  have c : 0 < f 0 := by
    have t := g.pos
    simp [f,zero_pow (show N ≠ 0 by omega)]
  obtain ⟨h,⟨ha,hb⟩,eq⟩ := intermediate_value_Ioo' rp.le hf.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (f r) (f 0) from ⟨a,c⟩)
  exact ⟨h,ha,hb,sub_eq_zero.mp eq⟩

end WilliamsSSE.Paper.Forbidden
end
