import Paper.ConeScale
import Paper.SignedLag

/-!
# Time multipliers of stationary isomorphisms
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

variable {g : D A ≃ₗ[ℤ] D B}

theorem transport (b : PerronPair B s u v) (e : StationaryIso g) :
    Scaled (b.functional.comp g.toLinearMap) s := by
  intro z
  change b.functional (g (time A z)) = s⁻¹ * b.functional (g z)
  rw [e,b.advance]

theorem rate_bound (a : PerronPair A r x y) (b : PerronPair B s u v)
    (e : StationaryIso g) : s ≤ r := by
  by_contra! h
  have d := (b.transport e).smaller a h
  obtain ⟨z,hz⟩ := b.has_positive
  obtain ⟨w,rfl⟩ := g.surjective z
  exact hz.ne' (DFunLike.congr_fun d w)

theorem rate_eq (a : PerronPair A r x y) (b : PerronPair B s u v)
    (e : StationaryIso g) : r = s := by
  have f : StationaryIso g.symm := by
    intro z
    apply g.injective
    rw [LinearEquiv.apply_symm_apply,e,LinearEquiv.apply_symm_apply]
  exact le_antisymm (b.rate_bound a f) (a.rate_bound b e)

def multiplier {A : Mat m m} {B : Mat n n} (x : Fin m → ℝ)
    (b : PerronPair B s u v) (g : D A ≃ₗ[ℤ] D B) :=
  samples (b.functional.comp g.toLinearMap) ⬝ᵥ x

theorem eval_map (a : PerronPair A r x y) (b : PerronPair B s u v)
    (e : StationaryIso g) (z : D A) :
    b.functional (g z) = multiplier x b g * a.functional z := by
  have k := a.rate_eq b e
  subst s
  exact (b.transport e).leading a z

theorem multiplier_ne_zero (a : PerronPair A r x y) (b : PerronPair B s u v)
    (e : StationaryIso g) : multiplier x b g ≠ 0 := by
  obtain ⟨z,hz⟩ := b.has_positive
  obtain ⟨w,rfl⟩ := g.surjective z
  intro h
  rw [a.eval_map b e,h,zero_mul] at hz
  exact lt_irrefl _ hz

end PerronPair

end WilliamsSSE.Paper.Stationary
end
