import Paper.StableCompare

/-! # Choosing the trace quotient without any semisimplicity assumption on the input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}
open Matrix Williams.Components Williams.PositiveDelay WilliamsSSE.Filtered Corner
variable {J K Z : Type} [Fintype J] [LinearOrder J] [Fintype K] [DecidableEq K]
  [PartialOrder Z] [Fintype Z] [DecidableEq Z] {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l : J → Z} {r : K → Z}
  {a : Linear.Frame A l q} {b : Linear.Frame D r q}
  {X : Matrix J K ℤ} {Y : Matrix K J ℤ}
variable [Algebra ℚ E] [FiniteDimensional ℚ E]
  [Algebra ℚ F] [FiniteDimensional ℚ F]
  {e f z : E} {I : Ideal E} {π : E →ₐ[ℚ] F}
  {d s s₀ n₀ α β γ η θ c t₁ t₂ : ℕ}
  {o : Basis (Fin s) ℚ E} {o' : Basis (Fin s₀) ℚ F}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ}

theorem choose_comparison
    (ds : finrank ℚ E=s) (p : Forms.Integral Λ.toAddSubgroup o)
    (r₁ : Forms.ProductBound o (2^α))
    (v : ∃ y, y*z=1) (j : z ∈ Λ) (g : 0<d) (g' : Forms.Fits d γ)
    (u : ∃ x ∈ Λ, z*x=d^q • (1:E))
    (O : Object Λ z e) (W : Object Λ z f) (b₁ : limited o (2^β) e) (b₂ : limited o (2^β) f)
    (a : Linear.Frame A l q) (b : Linear.Frame D r q) (pq : 0<q)
    (i : Forms.Fits q t₁) (i' : Forms.Fits c t₂)
    (obs : Observation Λ o (combined A D) ψ η θ)
    (sup : ∀ x, PhaseColor.Supported (Sum.elim l r) (ψ x))
    (w : Clock Λ z (combined A D) ψ (port a b) q c)
    (f₁ : Mark ψ (port a b) c e (Filtered.fst A D l r))
    (f₂ : Mark ψ (port a b) c f (Filtered.snd A D l r))
    (y : Pair Λ z e f) (c₁ : Eventually (combined A D) ψ y.forward)
    (c₂ : Eventually (combined A D) ψ y.back) (ra : Recurrent A) :
    ∃ s₀ n₀ N U V, n₀ ≤ s₀ ∧ s₀ ≤ s ∧ 0<N ∧
      Forms.Fits N (logicalBits (Fintype.card (J ⊕ K)) (Fintype.card J) (Fintype.card Z)
        s s₀ n₀ α β γ η θ t₁ t₂) ∧
      Lag A D U V N ∧ (WordLift a b ψ y.forward → Realizes A D U) := by
  have h : Order.Reduction (reduced E) 1 (regular E) :=
    Order.quotient isTrace (fun _ => Commute.one_left _)
  have l : ∀ x, x ∈ discard E ↔ reduced E x=0 :=
    fun x => (h.zero x).symm
  exact compare h l ds p r₁ v j g g' u O W b₁ b₂ a b pq i i' obs sup w f₁ f₂ y c₁ c₂ ra

end WilliamsSSE.Paper.StableOrder
end
