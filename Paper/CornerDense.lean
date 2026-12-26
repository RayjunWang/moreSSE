import Paper.CornerShift

/-! # Integral generators for every finite image of the kernel -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}

def stage (S : Set (Loop O)) (I : Ideal E) (n : ℕ) :=
  AddSubgroup.closure (dev '' {v | v ∈ S ∧ dev v ∈ I^n})

def Layers (S : Set (Loop O)) (I : Ideal E) (h : ℕ) :=
  ∀ n, 1 ≤ n → n < h → ∀ x ∈ Λ, Arrow e e x → x ∈ I^n →
    ∃ y ∈ stage S I n, x-y ∈ I^(n+1)

variable {S : Set (Loop O)}

theorem Layers.integral (g : Layers S I h) (p : 1 ≤ n) (l : n < h) (sub : S ⊆ P)
    (t : x ∈ Λ) (a : Arrow e e x) (b : x ∈ I^n) : x ∈ represented P I p := by
  have w : stage S I n ≤ represented P I p := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨u,⟨u₀,j⟩,rfl⟩
    exact represented_self p j (sub u₀)
  obtain ⟨y,r,s⟩ := g n p l x t a b
  exact (sub_add_cancel x y) ▸ (represented P I p).add_mem (represented_deeper p s) (w r)

theorem Layers.step (g : Layers S I h) (p : 1 ≤ n) (l : n < h) (sub : S ⊆ P)
    (r : Reduction Λ Ω π z h) (i : ∀ x ∈ I, π x=0)
    (d : Periodic Λ z m) (b : ∀ u : Loop O, u^m ∈ P)
    (a : ∀ u : Loop O, dev u ∈ I^(n+1) → u ∈ P)
    (u : Loop O) (t : dev u ∈ I^n) : u ∈ P := by
  apply layer_next p _ a
  obtain ⟨w,y,m',e',h',⟨k,c⟩,f',l',v⟩ := step_down r d (dev_inside r.mem u) (dev_arrow u) t O
  have jy := i y (Ideal.pow_le_self (by omega : n ≠ 0) l')
  obtain ⟨z,eq,_⟩ := r.principal O f' jy (show At Λ _ k y from c)
  have q : m • y ∈ represented P I p := by
    rw [← eq] at l' ⊢
    exact represented_multiple p l' (b z)
  rw [v]
  exact (represented P I p).add_mem (g.integral p l sub m' e' h') q

theorem Layers.generate (g : Layers S I h) (sub : S ⊆ P)
    (r : Reduction Λ Ω π z h) (i : ∀ x ∈ I, π x=0) (nil : I^h=⊥)
    (d : Periodic Λ z m) (b : ∀ u : Loop O, u^m ∈ P)
    (u : Loop O) (t : dev u ∈ I) : u ∈ P := by
  have w (n : ℕ) (p : 1 ≤ n) (l : n ≤ h) : ∀ u : Loop O, dev u ∈ I^n → u ∈ P := by
    revert p
    induction l using Nat.decreasingInduction with
    | self =>
      intro _ v e
      rw [nil,Ideal.mem_bot,dev,sub_eq_zero] at e
      rw [show v=1 from Loop.ext e]
      exact P.one_mem
    | of_succ n l ih => intro p;exact g.step p l sub r i d b (ih (by omega))
  exact w 1 le_rfl r.pos u (by rwa [Submodule.pow_one])

end WilliamsSSE.Paper.Corner
end
