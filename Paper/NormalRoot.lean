import Paper.NormalJoint

/-!
# The positive root of the common central polynomial
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open Williams.PositiveDelay Williams.Components Bridge
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}

variable {Z₀ : Scalar} {r R f : ℝ} {w : Rounding.S}

theorem at_one (d : Duration.Valid Z₀) (p : HubPole r R f (lift Z₀ () ()) w) :
    Bridge.value r (center Z₀) = 1 := by
  have z := p.zero (IP.one.sub (d.2.ip _ _))
  rw [← center_eq d,← map_one Bridge.series,← map_sub,Bridge.specialize,
    map_sub, map_one] at z
  exact (sub_eq_zero.mp z).symm

theorem center_positive (d : Duration.Valid Z₀) (p : HubPole r R f (lift Z₀ () ()) w) :
    ∃ n, n ≠ 0 ∧ 0 < PowerSeries.coeff n (lift Z₀ () ()) := by
  have h := at_one d p
  rw [← Bridge.specialize,center_eq d] at h
  by_contra! e
  have t : lift Z₀ () () = 0 := by
    apply PowerSeries.ext
    intro n
    rw [map_zero]
    by_cases b : n = 0
    · subst n
      rw [lift_coeff, d.1 0 (by decide),Matrix.zero_apply,Nat.cast_zero]
    exact le_antisymm (e n b) (by rw [lift_coeff]; positivity)
  simp [t,ev,Crossing.part] at h

theorem center_strict (d : Duration.Valid Z₀) (p : HubPole r R f (lift Z₀ () ()) w)
    {a b : ℝ} (u : 0 < a) (v : a < b) :
    Bridge.value a (center Z₀) < Bridge.value b (center Z₀) := by
  obtain ⟨i,e,hi⟩ := center_positive d p
  rw [← Bridge.specialize,← Bridge.specialize,center_eq d]
  have b0 := u.trans v
  apply Summable.tsum_lt_tsum _ (i:=i) _
    ((poly_inside u.le (d.2.ip () ())).absolutely u.le le_rfl).of_norm
    ((poly_inside b0.le (d.2.ip () ())).absolutely b0.le le_rfl).of_norm
  · intro j
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le v.le _)
      (by rw [lift_coeff]; positivity)
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ v u.le e) hi

end WilliamsSSE.Paper.Normalization
end
