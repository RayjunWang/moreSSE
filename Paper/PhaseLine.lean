import Paper.PhaseScalar

/-! # Each bright integer diagonal supplies a detecting character -/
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

structure Line (U : Matrix J J ℝ) (w : J → ℝ) : Prop where
  unit : ∀ {k : ℕ} {V}, U^k*V=U^k → multiplier w V=1
  product : ∀ {V W}, U*V=V*U → U*W=W*U →
    multiplier w (V*W)=multiplier w V*multiplier w W
  bright : ∀ {V}, U*V=V*U → 0<multiplier w V → ∃ n : ℕ, ∀ i j, 0 < (U^n*V) i j

theorem line [Nonempty J] (p : ∀ i j, 0<B i j) : ∃ w, Line (realM B) w := by
  obtain ⟨r,w,a,j,h⟩ := normal (q:=1) (A:=B) (by decide) (by rwa [pow_one])
  refine ⟨w,fun u => fixed h u,fun u v => times h p u v,?_⟩
  intro U u v
  apply strict h p
  intro i
  rw [scalar h p u,Pi.smul_apply,smul_eq_mul]
  exact mul_pos v (h.weight.pos i)

end WilliamsSSE.Paper.PhaseColor
end
