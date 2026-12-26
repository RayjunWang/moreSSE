import Paper.CornerReading

/-! # The action on all possible continuations of a cleared arrow -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
open Matrix Williams.PositiveDelay Williams.Components WilliamsSSE.Filtered
variable {J K P₀ : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [PartialOrder P₀]
  {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l₁ : J → P₀} {l₂ : K → P₀}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ} {η θ q c : ℕ}
variable {a : Linear.Frame A l₁ q} {b : Linear.Frame D l₂ q}
  {X Y : blocks A D l₁ l₂}
variable {M N : Linear.endos A l₁ q}

theorem ActsAs.product (obs : Observation Λ o (combined A D) ψ η θ)
    (w : Clock Λ z (combined A D) ψ (port a b) q c)
    (p : ActsAs a b ψ x M) (t : ActsAs a b ψ y N) :
    ActsAs a b ψ (x*y) (M*N) := by
  obtain ⟨i,X,h,g⟩ := p
  obtain ⟨j,Y,k,l⟩ := t
  refine ⟨_,_,h.product obs w k,?_⟩
  rw [Subring.coe_mul,g,l,fromBlocks_multiply,Submonoid.coe_mul]
  simp

theorem ActsAs.keeps (obs : Observation Λ o (combined A D) ψ η θ)
    (w : Clock Λ z (combined A D) ψ (port a b) q c)
    (p : ActsAs a b ψ x M)
    (i : (Linear.image A D l₁ q M).unop (Linear.state D 1)=Linear.state D 1)
    (t : WordLift a b ψ y) : WordLift a b ψ (x*y) := by
  have g : Linear.state D M = Linear.state D 1 := by
    change Linear.step M (Linear.state D 1)=Linear.state D 1 at i
    rwa [Linear.act,one_mul] at i
  have j : Linear.view A D M.val=Linear.view A D 1 := congrArg Subtype.val g
  obtain ⟨k,X,h,v⟩ := p
  obtain ⟨n,Y,e,l⟩ := t
  have r : Y.val.toBlocks₁₂ ∈ Linear.view A D M.val := by
    rw [j]
    show Linear.Lifts A D (1*Y.val.toBlocks₁₂)
    rwa [Matrix.one_mul]
  refine ⟨_,_,h.product obs w e,?_⟩
  rw [Subring.coe_mul,v,← fromBlocks_toBlocks Y.val,fromBlocks_multiply,toBlocks_fromBlocks₁₂,
    Matrix.zero_mul,add_zero]
  exact r

theorem acts_loop (obs : Observation Λ o (combined A D) ψ η θ)
    (w : Clock Λ z (combined A D) ψ (port a b) q c)
    (u : Mark ψ (port a b) c e (Filtered.fst A D l₁ l₂)) (t : z ∈ Λ)
    (v : Loop O) : ∃ M, ActsAs a b ψ v.val.forward M := by
  obtain ⟨k,g⟩ := v.val.exponent t
  obtain ⟨X,Y,i,_,r⟩ := integral_pair obs w u u g le_rfl
  have h := source_pair r
  exact ⟨⟨X.val.toBlocks₁₁,_,_,h⟩,_,_,i,source_shape r.a⟩

end WilliamsSSE.Paper.Corner
end
