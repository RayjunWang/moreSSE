import Paper.CornerPermute
import Paper.CornerAtLag

/-! # Stabilizing the initial continuation state preserves a realizing word -/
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

theorem continuation (O : Object Λ z e) (obs : Observation Λ o (combined A D) ψ η θ)
    (w : Clock Λ z (combined A D) ψ (port a b) q c)
    (u : Mark ψ (port a b) c e (Filtered.fst A D l₁ l₂)) (t : z ∈ Λ) :
    ∃ σ : Loop O →* Equiv.Perm (Linear.Space A D l₁ q),
      ∀ x : Pair Λ z e f, WordLift a b ψ x.forward → ∀ y,
        Same σ (Linear.state D 1) x y → WordLift a b ψ y.forward := by
  choose n h using fun v : Loop O => acts_loop obs w u t v
  let m (v : Loop O) := (Linear.image A D l₁ q (n v)).unop
  have mul (v w' : Loop O) : m (v*w') = m v * m w' := by
    have p := (h w').product obs w (h v)
    have t₁ := (h (v*w')).same p
    rw [map_mul,MulOpposite.unop_mul] at t₁
    exact t₁
  refine ⟨MonoidHom.mk' m mul,?_⟩
  rintro x g y ⟨v,r,rfl⟩
  exact (h v).keeps obs w r g

theorem WordLift.realizes {U : Matrix J K ℕ} (v : WordLift a b ψ x)
    (t : Reads ψ (port a b) n x X) (e : ints U=X.val.toBlocks₁₂) : Realizes A D U := by
  apply Linear.natural_iff.mp
  rw [e]
  exact v.all t

end WilliamsSSE.Paper.Corner
end
