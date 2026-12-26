import Paper.CornerSpace

/-! # The coordinates needed for an integral basis in a subspace -/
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

theorem small_lattice (p : Forms.Integral Λ.toAddSubgroup o)
    (g : K ≤ Submodule.span ℚ (subset Λ o H K)) :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, Forms.Integral (lattice Λ K) b ∧
      ∀ i, limited o (s*H) (b i).val := by
  let _ : FiniteDimensional ℚ E := Module.Finite.of_basis o
  obtain ⟨a,t⟩ := max_exists o K
  have w := spans g t
  let T := fun _ : Empty => (0 : Endo K)
  have h : Model (lattice Λ K) T := by
    refine ⟨top_unique ?_,fun i => i.elim⟩
    rw [← w]
    exact Submodule.span_mono fun _ v => v.1
  have v := t.regular (L:=lattice Λ K) fun u h i => p.2 u.val h i
  have c : finrank ℚ K ≤ s := by
    simpa only [finrank_eq_card_basis o,Fintype.card_fin] using K.finrank_le
  obtain ⟨b,m,y⟩ := Forms.choose rfl h (H:=H) ⟨v,w⟩ (Nat.mul_le_mul_right H c)
  exact ⟨b,m,fun i j => (t.bound (b i) j).trans (y.small i)⟩

theorem additive {b : Basis (Fin n) ℚ K} (p : Forms.Integral (lattice Λ K) b)
    {A : AddSubgroup E} (h : ∀ i, (b i).val ∈ A) (v : x ∈ K) (l : x ∈ Λ) : x ∈ A := by
  let y : K := ⟨x,v⟩
  change y.val ∈ A
  rw [← b.sum_repr y,Submodule.coe_sum]
  apply A.sum_mem
  intro i _
  obtain ⟨w,t⟩ := p.2 y l i
  rw [SetLike.val_smul,t,Int.cast_smul_eq_zsmul]
  exact A.zsmul_mem (h i) _

end WilliamsSSE.Paper.Corner
end
