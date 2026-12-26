import Paper.PhaseShape

/-! # Restricting the rational representation to its first block -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}
open Module Matrix Williams.PositiveDelay WilliamsSSE.Filtered
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [PartialOrder P] {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l : J → P} {r : K → P}
  {q c n : ℕ} {a : Linear.Frame A l q} {b : Linear.Frame D r q}
variable [Algebra ℚ E] {s α β : ℕ} {o : Basis (Fin s) ℚ E}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ}

theorem source_comm (w : Observation Λ o (combined A D) ψ α β) (x : E) :
    up (ints A^q)*(ψ x).toBlocks₁₁=(ψ x).toBlocks₁₁*up (ints A^q) := by
  rw [map_pow]
  apply Commute.pow_left
  change timeOf A*(ψ x).toBlocks₁₁=(ψ x).toBlocks₁₁*timeOf A
  have h := w.comm x
  rw [clock_sum,← fromBlocks_toBlocks (ψ x),fromBlocks_multiply,fromBlocks_multiply] at h
  simpa using congrArg Matrix.toBlocks₁₁ h

theorem source_mul (w : Observation Λ o (combined A D) ψ α β)
    (u : Mark ψ (port a b) c e (Filtered.fst A D l r)) (p : Arrow e e x) (v : Arrow e e y) :
    (ψ (x*y)).toBlocks₁₁=(ψ x).toBlocks₁₁*(ψ y).toBlocks₁₁ := by
  rw [w.product]
  conv_lhs => arg 1;rw [shape w u p,shape w u v]
  simp [fromBlocks_multiply]

theorem source_eventual (w : Observation Λ o (combined A D) ψ α β)
    (u : Mark ψ (port a b) c e (Filtered.fst A D l r)) (p : Arrow e e x)
    (g : Rounding.Good (up (ints A^q)) n (ψ x).toBlocks₁₁) :
    Eventually (combined A D) ψ x := by
  rw [map_pow] at g
  refine ⟨q*n,?_⟩
  unfold Rounding.Good
  rw [pow_mul,clock_sum,fromBlocks_diagonal_pow,fromBlocks_diagonal_pow,shape w u p,
    fromBlocks_multiply]
  rintro (i|i) (j|j) <;> simp
  exact g i j

end WilliamsSSE.Paper.PhaseColor
end
