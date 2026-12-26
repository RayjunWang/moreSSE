import Paper.PhaseLoop

/-! # Factoring all phase signs through the quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}
open Module
variable [Algebra ℚ E] {s a b : ℕ} {o : Basis (Fin s) ℚ E}
  {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℕ}
  {ψ : E →ₗ[ℚ] Matrix J J ℚ} {m : P → E → ℝ} {v : P → F → ℝ}

theorem Detects.complete (l : Detects A ψ e m)
    (g : Corner.Reduction Λ Ω π z h) (d : Function.Surjective π) (he : e*e=e)
    (t : Observation Λ o A ψ a b) (p : Pair Λ z e f)
    (u : Eventually A ψ p.forward) (w : Eventually A ψ p.back) :
    ∃ σ τ : F → P → ZMod 2, Colors (π e) (π f) σ τ ∧
      Sees A ψ e e (σ ∘ π) ∧ Sees A ψ e f (τ ∘ π) ∧ τ (π p.forward)=0 := by
  choose v r k using fun i => (l.char i).descend he g d
  have j := l.loop k
  refine ⟨vector v,fun y => vector v (y*π p.back),colors r (p.push π),j,
    by_reference j t p u w,?_⟩
  funext i
  change bit (v i (π p.forward*π p.back))=0
  rw [← map_mul,p.left,(r i).unit]
  exact (bit_zero _).mpr zero_lt_one

theorem count [Fintype P] :
    Forms.Fits (Nat.card (P → ZMod 2)) (Fintype.card P) := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card]
  exact le_rfl

end WilliamsSSE.Paper.PhaseColor
end
