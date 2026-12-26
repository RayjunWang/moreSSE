import Paper.PhaseSimultaneous
import Paper.CostOrbit

/-!
# Uniform exponential delay from positive reference blocks
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner Module Matrix Williams.PositiveDelay WilliamsSSE.Filtered
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f z : E} {π : E →+* F} {h : ℕ}
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {A : Matrix J J ℕ} {D : Matrix K K ℕ}
variable [Algebra ℚ E] {s α β L j : ℕ} {o : Basis (Fin s) ℚ E}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ}
  {S : Type} [AddCommGroup S] {χ : E → S}
variable [PartialOrder P] [Fintype P] [DecidableEq P] {l : J → P} {r : K → P}
  {q c : ℕ} {a : Linear.Frame A l q} {b : Linear.Frame D r q}

theorem delay_polynomial {d s α β L : ℕ → ℕ}
    (u : Costed d) (v : Costed s) (a : Costed α) (b : Costed β) (l : Costed L) :
    Costed (fun i => delayBits (d i) (s i) (α i) (β i) (L i)) :=
  Orbit.polynomial_polynomial u a (v.add (l.add b))

/-- Phase characters are obtained from the filtered, time-commuting
representation and a positive reference pair. The same exponent
works for every small loop and every small source-to-target factor. -/
theorem real_bound (w : Observation Λ o (combined A D) ψ α β)
    (u : Mark ψ (port a b) c e (Filtered.fst A D l r))
    (p : ∀ x, Supported (Sum.elim l r) (ψ x))
    (g : Corner.Reduction Λ Ω π z h) (d : Function.Surjective π) (he : e*e=e)
    (t : Pair Λ z e f) (i : Eventually (combined A D) ψ t.forward)
    (j : Eventually (combined A D) ψ t.back) :
    ∃ σ τ : F → P → ZMod 2, Colors (π e) (π f) σ τ ∧ τ (π t.forward)=0 ∧
      ∀ L, ∃ n, Forms.Fits n (delayBits (Fintype.card (J ⊕ K)) s α β L) ∧
        Uniform Λ o A D ψ e e (σ ∘ π) L n ∧ Uniform Λ o A D ψ e f (τ ∘ π) L n := by
  obtain ⟨σ,τ,k,w₁,w₂,m⟩ := visible w u p g d he t i j
  exact ⟨σ,τ,k,m,fun L => ⟨_,delay_size _ _ _ _ _,all_combinations w w₁ L,all_combinations w w₂ L⟩⟩

end WilliamsSSE.Paper.PhaseColor
end
