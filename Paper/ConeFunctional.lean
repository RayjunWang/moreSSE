import Paper.ConeColumn

/-!
# Perron evaluation as an integral linear map on the full direct limit
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Williams.PositiveDelay Matrix Filter Topology
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Perron (realM realM_pow Both other)
variable {m n : ℕ} {A : Mat m m} {B : Mat n n} {r s : ℝ}
  {x y : Fin m → ℝ} {u v : Fin n → ℝ}

namespace PerronPair

def atWeight (r : ℝ) (y : Fin m → ℝ) (i : ℕ) : Column m →ₗ[ℤ] ℝ :=
  r⁻¹^i • dot y

theorem compatible (h : PerronPair A r x y) (i j : ℕ) (e : i ≤ j) (z : Column m) :
    atWeight r y j (bond A i j e z) = atWeight r y i z := by
  change r⁻¹^j * dot y (ints (A^(j-i)) *ᵥ z) = r⁻¹^i * dot y z
  rw [h.scale]
  have g : r⁻¹^j = r⁻¹^i * r⁻¹^(j-i) := by rw [← pow_add,Nat.add_sub_of_le e]
  rw [g,mul_assoc,inv_pow r (j-i),inv_mul_cancel_left₀ (pow_ne_zero _ h.rate.ne')]

def functional (h : PerronPair A r x y) : D A →ₗ[ℤ] ℝ :=
  Module.DirectLimit.lift ℤ ℕ _ (bond A) (atWeight r y) (compatible h)

theorem eval_level (h : PerronPair A r x y) (i : ℕ) (z : Column m) :
    h.functional (atLevel A i z) = r⁻¹^i * dot y z :=
  Module.DirectLimit.lift_of _ _ _

theorem advance (h : PerronPair A r x y) (z : D A) :
    h.functional (time A z) = r⁻¹ * h.functional z := by
  obtain ⟨i,c,rfl⟩ := represent z
  rw [time_at,eval_level,eval_level,pow_succ',mul_assoc]

theorem eval_unit (h : PerronPair A r x y) (j : Fin m) :
    h.functional (atLevel A 0 (Pi.single j 1)) = y j := by
  rw [eval_level,pow_zero,one_mul]
  have e : toReal (Pi.single j 1) = Pi.single j 1 := by
    funext i
    by_cases t : i=j <;> simp [toReal,t]
  change y ⬝ᵥ toReal (Pi.single j 1) = _
  rw [e,dotProduct_single_one]

theorem has_positive (h : PerronPair A r x y) : ∃ z, 0 < h.functional z := by
  have ne : Nonempty (Fin m) := by
    by_contra! e
    have t := h.mass
    simp [dotProduct] at t
  obtain ⟨j⟩ := ne
  exact ⟨atLevel A 0 (Pi.single j 1),by rw [h.eval_unit]; exact h.weight j⟩

end PerronPair

end WilliamsSSE.Paper.Stationary
end
