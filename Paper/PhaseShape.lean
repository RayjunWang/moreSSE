import Paper.PhaseBlocks

/-! # The image of a source loop has only one nonzero block -/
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

theorem shape (w : Observation Λ o (combined A D) ψ α β)
    (u : Mark ψ (port a b) c e (Filtered.fst A D l r)) (p : Arrow e e x) :
    ψ x=fromBlocks (ψ x).toBlocks₁₁ 0 0 0 := by
  have i := u.left
  have j := u.right
  rw [first] at i j
  let M : Matrix (J ⊕ K) (J ⊕ K) ℚ := fromBlocks 1 0 0 0
  have g : M*ψ x=ψ x := by
    have h : ψ e*ψ x=ψ x := by rw [← w.product,p.src]
    conv_lhs => rhs;rw [← h]
    rw [← mul_assoc,show M*ψ e=ψ e from i,h]
  have v : ψ x*M=ψ x := by
    have h : ψ x*ψ e=ψ x := by rw [← w.product,p.dst]
    conv_lhs => lhs;rw [← h]
    rw [mul_assoc,show ψ e*M=ψ e from j,h]
  have t : M*ψ x*M=ψ x := by rw [g,v]
  conv_lhs at t => lhs;rhs;rw [← fromBlocks_toBlocks (ψ x)]
  simpa [M,fromBlocks_multiply] using t.symm

theorem source_unit (u : Mark ψ (port a b) c e (Filtered.fst A D l r)) :
    up (ints A^q)^c*(ψ e).toBlocks₁₁=up (ints A^q)^c := by
  have g := congrArg Matrix.toBlocks₁₁ u.full.symm
  simp only [Subring.coe_mul,Subring.coe_pow,map_mul,map_pow] at g
  rw [source_time,source_time,first] at g
  simpa using g

end WilliamsSSE.Paper.PhaseColor
end
