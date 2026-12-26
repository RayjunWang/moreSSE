import Paper.CornerSamples

/-! # A bounded set of generators that works for every finite target -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s : ℕ} {o : Module.Basis (Fin s) ℚ E}
open Module WilliamsSSE.Lattice
variable {K : Submodule ℚ E} {H B r : ℕ}

theorem universal [I.IsTwoSided] (w : Reduction Λ Ω π z h) (i : ∀ x ∈ I, π x = 0)
    (p : Forms.Integral Λ.toAddSubgroup o) (m : Forms.ProductBound o r)
    (a : Cover Λ o H I) (O : Object Λ z e) (l : limited o B e) :
    Layers (samples O o I (cap s r B H h)) I h := by
  rintro (_|k) t b x j c f
  · omega
  have g := (Cover.power m a k).project m O.idemp O.mem l
  obtain ⟨β,u,v⟩ := small_lattice p g
  refine ⟨x,?_,by simp⟩
  refine additive u ?_ (show x ∈ partOf (I^(k+1)) e from ⟨f,c⟩) j
  intro z
  have y : (β z).val ∈ I^(k+1) ∧ Arrow e e (β z).val := (β z).property
  have y' : (β z).val ∈ I := Ideal.pow_le_self (by omega : k+1≠0) y.1
  have b₀ : (β z).val ∈ Λ := u.1 z
  obtain ⟨v₀,e₀,_⟩ := w.principal O y.2 (i _ y') (At.integral b₀)
  apply AddSubgroup.subset_closure
  refine ⟨v₀,⟨?_,by rw [e₀];exact y.1⟩,e₀⟩
  change dev v₀ ∈ I ∧ dev v₀ ∈ Λ ∧ limited o _ (dev v₀)
  rw [e₀]
  have l₀ := cap_le s r B H (by omega : k ≤ h)
  exact ⟨y',b₀,fun j => (v z j).trans (by exact_mod_cast l₀)⟩

end WilliamsSSE.Paper.Corner
end
