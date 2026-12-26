import Paper.PhaseClear

/-! # Positive multipliers force eventual nonnegativity in the full filtration -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}
open Matrix Finset Williams.PositiveDelay WilliamsSSE.Filtered
open _root_.WilliamsSSE.Paper.Oscillation Perron
variable {J : Type} [Fintype J] [DecidableEq J] {k q n : ℕ}
  {B : Matrix J J ℕ} {U V : Matrix J J ℝ} {w a : J → ℝ} {r : ℝ} {j : J}
variable [PartialOrder P] [DecidableEq P] {l : J → P}
  {X Y : Matrix J J ℚ} {C Z : Matrix J J ℤ}

theorem phase_positive (c : Allowed l l C) (p : P) {w : fibre l p → ℝ}
    (t : Line (face l p (up C)) w) (u : Supported l X) (h : up C*X=X*up C)
    (v : 0<multiplier w (face l p X)) :
    ∃ n, ∀ i j : fibre l p, 0 < (up C^n*X) i.val j.val := by
  obtain ⟨n,g⟩ := t.bright (face_commute p c u h) v
  rw [← face_pow p c,← face_mul p (supports_pow c _) u] at g
  refine ⟨n,fun i j => ?_⟩
  have b : 0 < (↑((up C^n*X) i.val j.val) : ℝ) := g i j
  exact_mod_cast b

theorem all_plus (c : Allowed l l C) (z : Allowed l l Z) {d : ℕ} (k : 0<d) (e : up Z=(d:ℚ) • X)
    (w : ∀ p : P, ∃ n, ∀ i j : fibre l p, 0 < (up C^n*X) i.val j.val) :
    AllPlus l l C Z := by
  intro p
  obtain ⟨n,h⟩ := w p
  refine ⟨n,?_⟩
  intro i j
  have b : 0 < (up C^n*up Z) i.val j.val := by
    rw [e,mul_smul_comm,Matrix.smul_apply,smul_eq_mul]
    exact mul_pos (by positivity) (h i j)
  rw [← map_pow,← map_mul,up_apply] at b
  rw [← part_pow p c,← part_mul p (c.pow n) z]
  exact (Int.cast_pos (R:=ℚ)).mp b

variable [Fintype P]

theorem eventual (c : Filled l l C) (o : Function.Surjective l)
    {a : ∀ p : P, fibre l p → ℝ} (r : ∀ p, Line (face l p (up C)) (a p))
    (u : Supported l X) (h : up C*X=X*up C)
    (v : ∀ p, 0<multiplier (a p) (face l p X)) :
    ∃ n, Rounding.Good (up C) n X := by
  obtain ⟨d,Z,k,e,z,b⟩ := integral_lift u h
  have l₀ := all_plus c.supp z k e (fun p => phase_positive c.supp p (r p) u h (v p))
  obtain ⟨n,g⟩ := filled_after o o c c b z l₀
  refine ⟨n,fun i j => ?_⟩
  have w : 0 ≤ up (C^n*Z) i j := by
    rw [up_apply]
    exact_mod_cast (g n le_rfl).good i j
  rw [map_mul,map_pow,e,mul_smul_comm,Matrix.smul_apply,smul_eq_mul] at w
  exact nonneg_of_mul_nonneg_right w (by positivity : (0:ℚ)<d)

end WilliamsSSE.Paper.PhaseColor
end
