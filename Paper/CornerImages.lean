import Paper.CornerUniform

/-! # Finite characters on the full localization factor through the generated image -/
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

variable {G : Type} [Group G] [Finite G]
  {A : Subgroup G} {S : Set (Loop O)} {O' : Object Ω (π z) (π e)}

theorem kernel_image (u : Forms.Integral Λ.toAddSubgroup o)
    (w : Reduction Λ Ω π z h) (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (l : Layers S I h) (σ : Loop O →* G) (a : ∀ s ∈ S, σ s ∈ A)
    (v : Loop O) (t : w.drop O O' v = 1) : σ v ∈ A := by
  have g := returns u Nat.card_pos w.mem (m:=Nat.card G)
  have b : ∀ v : Loop O, v^(Nat.card G) ∈ A.comap σ := by
    intro v
    rw [Subgroup.mem_comap,map_pow,pow_card_eq_one']
    exact A.one_mem
  apply l.generate (P:=A.comap σ) (fun _ b => a _ b) w (fun x => (i x).mp) nil g b
  apply (i _).mpr
  have q : π v.val.forward = π e := congrArg (fun y : Loop O' => y.val.forward) t
  rw [dev,map_sub,q,sub_self]

theorem full_image (u : Forms.Integral Λ.toAddSubgroup o)
    (w : Reduction Λ Ω π z h) (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (l : Layers S I h) (σ : Loop O →* G) (a : ∀ s ∈ S, σ s ∈ A)
    (q : ∀ v : Loop O', ∃ u, w.drop O O' u=v ∧ σ u ∈ A)
    (v : Loop O) : σ v ∈ A := by
  obtain ⟨y,t,c⟩ := q (w.drop O O' v)
  have j : σ (v*y⁻¹) ∈ A := kernel_image u w i nil l σ a _
    (O':=O') (by rw [map_mul,map_inv,t,mul_inv_cancel])
  simpa using A.mul_mem j c

end WilliamsSSE.Paper.Corner
end
