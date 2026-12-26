import Paper.ForbiddenSigns

/-! # Application to every unit expansion -/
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

open Side Williams.Subdivision

theorem block_eq (g : Data k) :
    Lifted (z:S) (source g).D (target g).D (source g).L (O k) (target g).L (O k)
      (word k).val (1:G).val (target g).col 0 := by
  rw [finish]
  exact (target g).compare g

theorem connect (g : Data k) :
    Connected (code (full (source g))) (code (full (target g))) := by
  obtain ⟨h,e⟩ := root g
  exact certificate_to_sse (show 3 ≤ Fintype.card (Fin 3) by simp) (by simpa only [Fintype.card_fin] using g.window)
    e.pos e.le hrR basic_root zero_lt_one (by simp) (e.test g) (low_list g)
    (inverse_prefix (32*N)) ((source g).test g) ((target g).test g)
    (elem k) (Rounding.Elementary.one k) (flat g) (block_eq g) (e.sign g)

/-- The actual example with three marks and cutoff 65536.
The first operation is the one on the far right of the commutator. -/
theorem example_result :
    2 * depth = 65536 ∧
    (∀ w : S, PowerSeries.coeff depth
      ((1 - ((below depth).value⁻¹).val * Mx (source data) w) 1 0) = -1) ∧
    Connected (code (full (source data))) (code (full (target data))) ∧
    ∀ A : Expansion (code (full (source data))), ∀ B : Expansion (code (full (target data))),
      Subdivision.SSE A.graph B.graph :=
  ⟨by decide,impossible data,connect data,(connect data).sse⟩

end WilliamsSSE.Paper.Forbidden
end
