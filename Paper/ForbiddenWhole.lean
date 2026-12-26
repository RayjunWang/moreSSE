import Paper.ForbiddenShift

/-! # All direct entries and both off-diagonal blocks are integral -/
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

theorem shift_int (g : Data k) (i : I) : Whole (s.correction i) := by
  have hk := g.large
  apply Whole.divide
  rw [s.quotient,mul_assoc]
  exact ((Whole.sum _ (s.integer i)).mul (Whole.beta (by omega))).sub (s.enter i)

theorem direct_int (g : Data k) (i j : I) : Whole (s.Q i j) := by
  have hk := g.large
  have e : Whole ((1:PM) i j) := by
    rw [Matrix.one_apply]
    split
    · exact Whole.one
    · exact Whole.zero
  have l : Whole ((s.U-1) i j) := (s.integer i j).sub e
  have h : Whole d := Whole.one.sub Whole.hub
  apply Whole.divide
  rw [eq_sub_of_add_eq (s.via i j)]
  exact ((h.mul l.neg).add ((Whole.delta (by omega)).mul
    (Whole.sum _ (s.integer i)))).sub ((s.enter i).mul (Whole.beta (by omega)))

theorem entries (g : Data k) (i : I) : Hub.Good (s.L i) := by
  have hk := g.pos
  exact positive_delay (by omega : 0 < 3*N) (s.xpos i).le (s.enter i)

theorem exits (g : Data k) (i : I) : Hub.Good (O k i) := by
  have hk := g.large
  exact positive_delay (by omega : 0 < N) btp.le (Whole.beta (by omega))

end Side

end WilliamsSSE.Paper.Forbidden
end
