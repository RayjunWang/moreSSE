import Paper.CornerCoordinates

/-! # Integer coordinates of maps between distinct projective summands -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}

theorem whole (u : Data Λ o e b) (v : Data Λ o f c) (φ : part e →ₗ[ℚ] part f) :
    Local.Whole (LinearMap.toMatrix b c φ) ↔
      ∀ a : part e, a.val ∈ Λ → (φ a).val ∈ Λ := by
  constructor
  · rintro ⟨A,p⟩ a h
    change φ a ∈ grid Λ f
    rw [← b.sum_repr a,map_sum]
    apply AddSubgroup.sum_mem
    intro j _
    obtain ⟨r,z⟩ := u.basis.2 a h j
    rw [map_smul,z]
    have l : (r:ℚ) • φ (b j) = r • φ (b j) := Int.cast_smul_eq_zsmul ℚ r (φ (b j))
    rw [l]
    apply AddSubgroup.zsmul_mem
    apply Local.point v.basis
    exact fun i => ⟨A i j,by rw [← LinearMap.toMatrix_apply,← p,Forms.rational_apply]⟩
  intro h
  let A : Forms.Square n := Matrix.of fun i j => ⌊c.repr (φ (b j)) i⌋
  refine ⟨A,?_⟩
  ext i j
  rw [Forms.rational_apply,LinearMap.toMatrix_apply]
  obtain ⟨r,t⟩ := v.basis.2 _ (h _ (u.basis.1 j)) i
  simp only [A,Matrix.of_apply,t,Int.floor_intCast]

theorem integral (u : Data Λ o e b) (v : Data Λ o f c) (p : Arrow e f x) :
    Local.Whole (array b c p) ↔ x ∈ Λ := by
  rw [array,whole u v]
  constructor
  · intro h
    have r : e*x ∈ Λ := h (base u.fixed) u.mem
    rwa [p.src] at r
  exact fun h _ a => Λ.mul_mem a h

def Inside (Λ : Subring E) (z x : E) := ∃ m : ℕ, z^m*x ∈ Λ

end WilliamsSSE.Paper.Corner
end
