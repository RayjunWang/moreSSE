import Paper.PhaseTop

/-! # Existence of detecting phase characters on the two-object representation -/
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

variable [Fintype P] [DecidableEq P]

theorem detects (w : Observation Λ o (combined A D) ψ α β)
    (u : Mark ψ (port a b) c e (Filtered.fst A D l r))
    (p : ∀ x, Supported (Sum.elim l r) (ψ x)) :
    ∃ m : P → E → ℝ, Detects (combined A D) ψ e m := by
  let χ := fun x => (ψ x).toBlocks₁₁
  have q : Source (ints A^q) l e χ c := by
    refine ⟨a.onto,a.fills,source_unit u,?_,source_comm w,?_,fun x y => source_mul w u x y⟩
    · intro x i j v
      exact p x (.inl i) (.inl j) v
    · intro x y
      unfold χ
      rw [map_sub]
      rfl
  exact q.detects (fun _ h _ t => source_eventual w u h t)

theorem visible (w : Observation Λ o (combined A D) ψ α β)
    (u : Mark ψ (port a b) c e (Filtered.fst A D l r))
    (p : ∀ x, Supported (Sum.elim l r) (ψ x))
    (g : Corner.Reduction Λ Ω π z h) (d : Function.Surjective π) (he : e*e=e)
    (t : Pair Λ z e f) (i : Eventually (combined A D) ψ t.forward)
    (j : Eventually (combined A D) ψ t.back) :
    ∃ σ τ : F → P → ZMod 2, Colors (π e) (π f) σ τ ∧
      Sees (combined A D) ψ e e (σ ∘ π) ∧ Sees (combined A D) ψ e f (τ ∘ π) ∧
      τ (π t.forward)=0 := by
  obtain ⟨_,l⟩ := detects w u p
  exact l.complete g d he w t i j

end WilliamsSSE.Paper.PhaseColor
end
