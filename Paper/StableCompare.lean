import Paper.StableWitness

/-! # A short witness using the trace quotient of the given order -/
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

def logicalBits (D j m s s₀ n₀ α β γ η θ t₁ t₂ : ℕ) :=
  lagBits D s s₀ n₀ α β γ (sectionBits s s₀ α) η θ (coverBits s α)
    (qTableBits s s₀ α) (imageBits s s₀ α β) m
    (m+Comparisons.stateBits j) (s+1) t₁ t₂

theorem budget (x : ℕ) : Forms.Fits (2^x) x := le_rfl

theorem compare [I.IsTwoSided]
    (h : Order.Reduction π 1 (regular E)) (t : ∀ x, x ∈ I ↔ π x=0)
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
  let s₀ := finrank ℚ F
  let n₀ := finrank ℚ (part (π e))
  have u₁ := vanish h t ds
  have h₁ := project_clock O.central v j t u₁
  obtain ⟨o',r₂⟩ := reduce_basis h p r₁ t (n:=s₀) rfl
  have h₂ := project_data h r₂ O.central j g u
  obtain ⟨σ,τ,m,c₃,c₄,g₀⟩ := PhaseColor.visible obs f₁ sup h₁ h.onto O.idemp y c₁ c₂
  have a₁ : n₀ ≤ s₀ := Corner.dim o' _
  have a₂ : s₀ ≤ s := (shrink h).trans_eq ds
  have a₃ : finrank ℚ (part (π f))=n₀ := (equal_parts (y.push π.toRingHom)).symm
  obtain ⟨N,U,V,p₁,p₂,q₁,q₂⟩ :=
    lag_realizes h₁ r₂.section_bound r₂.integral r₁ (budget _) (budget _) (budget _)
      O W b₁ b₂ t u₁ p r₂.cover h₂ (r₂.limit b₁) (r₂.limit b₂) rfl a₃ m
      PhaseColor.count (budget _) (budget _) g' (budget _) y g₀ obs c₃ c₄ a b w f₁ f₂ pq i i' ra
  exact ⟨s₀,n₀,N,U,V,a₁,a₂,p₁,p₂,q₁,q₂⟩

end WilliamsSSE.Paper.StableOrder
end
