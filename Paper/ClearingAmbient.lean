import Paper.ClearingIntrinsic

/-! # Comparison between the two definitions of a filtered action -/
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

variable {L : ℕ} {f : space π ≃ₗ[ℚ] space ρ}

theorem FilteredIso.map (h : FilteredIso u v L f) :
    Map A B r s L π ρ (extend u f) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Matrix.ext_iff_vecMul]
    intro x
    rw [← vecMul_vecMul,extend_eval,extend_eval]
    exact congrArg (fun y => (f y).val) (project_val u (project u x))
  · rw [Matrix.ext_iff_vecMul]
    intro x
    rw [← vecMul_vecMul,extend_eval,stable]
  · rw [Matrix.ext_iff_vecMul]
    intro x
    rw [← vecMul_vecMul,← vecMul_vecMul,extend_eval,extend_eval,tick_project,h.time]
    rfl
  · intro x hx
    have e := (h.group ⟨x,hx.1⟩).mp hx
    rw [← extend_stable u f] at e
    exact e
  · intro x hx H hp hH
    have e := (h.filter ⟨x,hx⟩ H hp).mp hH
    rw [← extend_stable u f] at e
    exact e

theorem left_inverse (u : Base A r q π) (v : Base B s q ρ)
    (f : space π ≃ₗ[ℚ] space ρ) : extend u f * extend v f.symm = π := by
  rw [Matrix.ext_iff_vecMul]
  intro x
  rw [← vecMul_vecMul,extend_eval u f x,extend_stable,LinearEquiv.symm_apply_apply]
  rfl

theorem FilteredIso.ambient (h : FilteredIso u v L f) :
    Iso A B r s L π ρ (extend u f) (extend v f.symm) :=
  ⟨h.map,h.reverse.map,left_inverse u v f,left_inverse v u f.symm⟩

theorem FilteredIso.lemma_sign [DecidableEq P] [Fintype P] (h : FilteredIso u v L f)
    (hl : 0 < L) : ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∃ Z Y,
      Reads B q a (extend u f) Z ∧ Reads A q b (extend v f.symm) Y ∧
      Linear.Pair A B r s q Z Y (a+b) ∧
      (PhaseSigns r s (ints A^q) (ints B^q) Z ↔
        EventuallyPositive A B L (extend u f) (extend v f.symm)) :=
  test hl u v h.ambient

end WilliamsSSE.Paper.Clearing
end
