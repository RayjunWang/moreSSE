import Paper.StableEnds

/-! # Application to an arbitrary rational realization of the two blocks -/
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
variable {ι : E →ₐ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ}
  {i : blocks A D l r →+* E}
open WilliamsSSE.Linear (Height)

theorem Projection.comparison
    (a : Linear.Frame A l q) (b : Linear.Frame D r q)
    (proj : Projection (i (port a b)) P (n+1)) (compat : ∀ x, ι (i x)=up x.val)
    (ds : finrank ℚ E=s)
    (r₁ : Forms.ProductBound o (2^α)) (g : 0<d) (g' : Forms.Fits d γ)
    (u : ∃ x ∈ adjoin i.range proj, clock (i (port a b)) P*x=d^q • (1:E))
    (j : ∀ U : blocks A D l r, Height U.val 1 → limited o (2^β) (P*i U))
    (pq : 0<q) (q₁ : Forms.Fits q t₁) (q₂ : Forms.Fits (n+1) t₂)
    (obs : Observation (adjoin i.range proj) o (combined A D) (watch ι P) η θ)
    (sup : ∀ x, PhaseColor.Supported (Sum.elim l r) (watch ι P x))
    (h : Linear.Pair A D l r q X Y k) (k₁ : Good X) (k₂ : Good Y) (ra : Recurrent A) :
    ∃ s₀ n₀ N U V, n₀ ≤ s₀ ∧ s₀ ≤ s ∧ 0<N ∧
      Forms.Fits N (logicalBits (Fintype.card (J ⊕ K)) (Fintype.card J) (Fintype.card Z)
        s s₀ n₀ α β γ η θ t₁ t₂) ∧
      Lag A D U V N ∧ (Linear.Lifts A D X → Realizes A D U) := by
  obtain ⟨U,V,t,l₁,l₂,m⟩ := witness a b h k₁ k₂
  have q₀ := PhaseColor.clock_q a b
  obtain ⟨y,v,w,p⟩ := proj.positive compat q₀ t (tick_pos a b) l₁ l₂
  obtain ⟨a₁,a₂⟩ := left_end A D l r
  obtain ⟨b₁,b₂⟩ := right_end A D l r
  have O := proj.object (Λ:=i.range) ⟨Filtered.fst A D l r,rfl⟩
    (by rw [← map_mul,a₁])
  have W := proj.object (Λ:=i.range) ⟨Filtered.snd A D l r,rfl⟩
    (by rw [← map_mul,b₁])
  obtain ⟨s₀,n₀,N,U',V',d₁,d₂,n₁,n₂,t',l'⟩ := choose_comparison ds obs.integral r₁
    proj.unit (clock_mem proj ⟨_,rfl⟩) g g' u O W (j _ a₂) (j _ b₂)
    a b pq q₁ q₂ obs sup (proj.timing compat q₀)
    (proj.mark compat a₁ (tick_center a b _)) (proj.mark compat b₁ (tick_center a b _))
    y v w ra
  exact ⟨s₀,n₀,N,U',V',d₁,d₂,n₁,n₂,t',fun l => l' (lift_source p m l)⟩

end WilliamsSSE.Paper.StableOrder
end
