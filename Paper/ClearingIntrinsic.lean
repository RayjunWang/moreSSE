import Paper.ClearingSpace

/-! # Extending a signed filtered isomorphism by the projection -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}
variable [PartialOrder P] {r : I → P} {s : J → P}
  {E : Type} [Fintype E] {l : E → P}
  {π : Matrix I I ℚ} {ρ : Matrix J J ℚ}
  {X : Matrix I J ℚ} {W : Matrix J I ℚ}
  {x : I → ℚ}
variable {u : Base A r q π} {v : Base B s q ρ}

/-- Only the restriction to the stable subspace is specified by the input. -/
structure FilteredIso (u : Base A r q π) (v : Base B s q ρ)
    (L : ℕ) (f : space π ≃ₗ[ℚ] space ρ) : Prop where
  time : ∀ x, f (tick u x) = tick v (f x)
  group : ∀ x : space π, GroupRow A L π x.val ↔ GroupRow B L ρ (f x).val
  filter : ∀ (x : space π) H, IsUpperSet H → (Within r H x.val ↔ Within s H (f x).val)

variable {L : ℕ} {f : space π ≃ₗ[ℚ] space ρ}

theorem FilteredIso.reverse (h : FilteredIso u v L f) : FilteredIso v u L f.symm where
  time := by
    intro y
    apply f.injective
    rw [h.time,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  group := by
    intro y
    have a := (h.group (f.symm y)).symm
    rwa [LinearEquiv.apply_symm_apply] at a
  filter := by
    intro y H t
    have a := (h.filter (f.symm y) H t).symm
    rwa [LinearEquiv.apply_symm_apply] at a

def extend (u : Base A r q π) (f : space π ≃ₗ[ℚ] space ρ) : Matrix I J ℚ :=
  (LinearMap.toMatrix' ((space ρ).subtype.comp (f.toLinearMap.comp (project u))))ᵀ

omit [DecidableEq J] in
theorem extend_eval (u : Base A r q π) (f : space π ≃ₗ[ℚ] space ρ) (x : I → ℚ) :
    x ᵥ* extend u f = (f (project u x)).val := by
  rw [extend,vecMul_transpose,LinearMap.toMatrix'_mulVec]
  rfl

omit [DecidableEq J] in
theorem extend_stable (u : Base A r q π) (f : space π ≃ₗ[ℚ] space ρ) (x : space π) :
    x.val ᵥ* extend u f = (f x).val := by rw [extend_eval,project_val]

end WilliamsSSE.Paper.Clearing
end
