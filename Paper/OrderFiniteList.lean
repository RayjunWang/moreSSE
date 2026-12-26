import Paper.OrderFiniteKernel

/-! # Combining lifts of quotient generators and the kernel list -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open Corner Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F} {z : E}
  {π : E →+* F} {h : ℕ} {a : Central Λ z} {b : Central Ω (π z)}
variable [Algebra ℚ E] {s : ℕ} {o : Basis (Fin s) ℚ E} {I : Ideal E}
  {G : Type} [Group G] [Finite G] {A : Subgroup G}

theorem combine {R P : Type} [Group R] [Group P]
    (π : R →* P) (T : List R) (p : ∀ y, y ∈ Submonoid.closure {x | x ∈ T.map π})
    (k : ∀ {G : Type} [Group G] [Finite G] (σ : R →* G) (A : Subgroup G),
      (∀ x ∈ T, σ x ∈ A) → ∀ v, π v=1 → σ v ∈ A) :
    AllImages T := by
  intro G _ _ σ x
  let A := finite_group (Submonoid.closure {g | g ∈ T.map σ})
  have r (t) (ht : t ∈ T) : σ t ∈ A := Submonoid.subset_closure (List.mem_map_of_mem ht)
  have f (y : P) : ∃ v, π v=y ∧ σ v ∈ A := by
    induction p y using Submonoid.closure_induction with
    | mem y h =>
      obtain ⟨t,h₁,rfl⟩ := List.mem_map.mp h
      exact ⟨t,rfl,r _ h₁⟩
    | one => exact ⟨1,by simp,by simp⟩
    | mul _ _ _ _ l s =>
      obtain ⟨t,rfl,h⟩ := l
      obtain ⟨u,rfl,g⟩ := s
      exact ⟨t*u,map_mul _ _ _,by rw [map_mul];exact A.mul_mem h g⟩
  obtain ⟨v,e,w⟩ := f (π x)
  have c := k σ A r (x*v⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
  change σ x ∈ A
  simpa using A.mul_mem c w

theorem together (u : Forms.Integral Λ.toAddSubgroup o)
    (w : Reduction Λ Ω π z h) (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    {S : Set (Loop (whole a))} (l : Layers S I h)
    (T : List (ringAt a)ˣ) (p : ∀ x ∈ S, readUnit a x ∈ T)
    {L : List (ringAt b)ˣ} (g : Generates L) (q : ∀ v ∈ L, v ∈ T.map (down a b w)) :
    AllImages T := by
  refine combine (down a b w) T (fun y => Submonoid.closure_mono q (g y)) ?_
  intro G _ _ σ A c
  exact kernel u w i nil l σ (fun x hx => c _ (p x hx))

end WilliamsSSE.Paper.OrderLocalization
end
