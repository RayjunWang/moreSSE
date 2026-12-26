import Paper.CornerChoice

/-! # Combining integral corrections with lifts of a generating set in the quotient -/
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
variable {G M : Type} [Group G] [Finite G] [Monoid M]
  {A : Subgroup G} {S T : Set (Loop O)} {O' : Object Ω (π z) (π e)} {D : Set M}

theorem choose_all [I.IsTwoSided] [Finite D] (O : Object Λ z e)
    (w : Reduction Λ Ω π z h) (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (u : Forms.Integral Λ.toAddSubgroup o) (m : Forms.ProductBound o r)
    (a : Cover Λ o H I) (l : limited o B e)
    (q : Loop O' →* M) (f : Function.Injective q)
    (b : ∀ v, q v ∈ Submonoid.closure D)
    (p : ∀ x ∈ D, ∃ v, q v=x ∧ Cleared Ω (π z) k v.val.forward v.val.back) :
    ∃ T : Set (Loop O), Finite T ∧ Nat.card T ≤ (2*cap s r B H h+1)^s + Nat.card D ∧ All T ∧
      ∀ v ∈ T, Controlled (q.comp (w.drop O O')) D (2*h*k) v := by
  let S := samples O o I (cap s r B H h)
  obtain ⟨i₁,i₂⟩ := sample_bound u O I (cap s r B H h)
  let _ : Finite S := i₁
  let g := q.comp (w.drop O O')
  have α (v : Loop O) (y : v ∈ S) : Controlled g D (2*h*k) v := by
    obtain ⟨⟨t,t'⟩,e'⟩ := kernel_sample w (fun x => (i x).mp) y
    have z' : w.drop O O' v = 1 := Loop.ext e'
    refine ⟨.inl (by rw [show g v=q (w.drop O O' v) from rfl,z',map_one]),?_,?_⟩
    · exact At.mono w.mem (show At Λ z 0 _ from t) (Nat.zero_le _)
    exact At.mono w.mem (show At Λ z 0 _ from t') (Nat.zero_le _)
  have β (x : M) (y : x ∈ D) :
      ∃ v, g v=x ∧ Cleared Λ z (2*h*k) v.val.forward v.val.back := by
    obtain ⟨v,rfl,t⟩ := p x y
    obtain ⟨j,e',_,d⟩ := w.lift O O v.val t
    exact ⟨⟨j⟩,congrArg q (Loop.ext e'),d⟩
  obtain ⟨T,c,d,t,j,l'⟩ := selection g D S α β
  refine ⟨T,c,d.trans (Nat.add_le_add_right i₂ _),?_,l'⟩
  exact cover_all u w i nil (universal w (fun x => (i x).mp) u m a O l) t q f b j

end WilliamsSSE.Paper.Corner
end
