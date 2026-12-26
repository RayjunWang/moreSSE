import Paper.OrderReducedCodes

/-! # Finite-image generators for an arbitrary finite-dimensional rational algebra -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open Corner Module Matrix
variable {E F : Type} [Ring E] [Ring F] [Algebra ℚ E] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {z : E}
  {π : E →ₐ[ℚ] F} {h s n m r d B H : ℕ} {a : Central Λ z} {b : Central Ω (π z)}
  {o : Basis (Fin s) ℚ E} {c : Basis (Fin n) ℚ F} {I : Ideal E}
open StableOrder WilliamsSSE.Order
variable {y : E} {J : F →ₗ[ℚ] E}

theorem table_bound (o : Basis (Fin s) ℚ E) :
    Forms.ProductBound o (2^height (table o)) := by
  intro i j k
  exact (product o i j k).trans (Nat.cast_le.mpr (Nat.lt_two_pow_self).le)

theorem arbitrary [FiniteDimensional ℚ E]
    (a : Central Λ z) (u : Forms.Integral Λ.toAddSubgroup o) :
    let π := reduced E
    ∃ (n : ℕ) (c : Basis (Fin n) ℚ (E ⧸ discard E)) (J : (E ⧸ discard E) →ₗ[ℚ] E) (y : E),
      z*y=1 ∧ Reduced Λ π (discard E) o c (height (table o)) ∧
      Section Λ (imageRing Λ π) π J ∧
      ∃ T : List (ringAt a)ˣ, AllImages T ∧ T.map (enc o) = result o π c J z y := by
  intro π
  have q : WilliamsSSE.Order.Reduction π 1 (regular E) :=
    WilliamsSSE.Order.quotient isTrace (fun _ => Commute.one_left _)
  have i : ∀ x, x ∈ discard E ↔ π x=0 := fun x => (q.zero x).symm
  have nil := vanish q i ((Module.finrank_eq_card_basis o).trans (Fintype.card_fin s))
  have w := project_clock a.comm a.unit.exists_left_inv a.mem i nil
  obtain ⟨c,p⟩ := reduce_basis q u (table_bound o) i rfl
  obtain ⟨J,j⟩ := section_of_basis w p.integral
  obtain ⟨y,e⟩ := a.unit.exists_right_inv
  exact ⟨_,c,J,y,e,p,j,reduced_codes a u q i p e j⟩

end WilliamsSSE.Paper.OrderLocalization
end
