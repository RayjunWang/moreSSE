import Paper.QuotientNorm

/-! # Short spanning vectors in the kernel and lifts of the quotient basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open WilliamsSSE.Lattice WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Algebra ℚ E] [Ring F] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {π : E →ₐ[ℚ] F} {I : Ideal E}
  {s m r b n h u H v B i j ℓ : ℕ} {o : Basis (Fin s) ℚ E} {o' : Basis (Fin n) ℚ F}
  {a : Gauge E} {g : Gauge F} {D : Fin s → Dual ℚ F} {x y : E}

variable [FiniteDimensional ℚ E] {M t : ℕ}

theorem cover_section (p : Peak a o.coord) (z : Forms.Integral Λ.toAddSubgroup o)
    (e : ∀ x, x ∈ I ↔ π x=0) (q : Peak g D)
    (w : Equations Λ.toAddSubgroup a M (pullTests D π)) (u : Forms.Fits M v)
    (w' : SmallBasis (imageRing Λ π).toAddSubgroup g H o') (u' : Forms.Fits H t) :
    Corner.Cover Λ o (2^Elimination.smallBits s s v 0) I ∧
    Corner.SectionSize Λ o o' π.toRingHom (2^Elimination.liftBits s s v 0 t) := by
  obtain ⟨c,f⟩ := Elimination.solve (coord_small p z) w (vanishes q π) u Forms.oneBit
  rw [Fintype.card_fin] at c f
  constructor
  · intro x h
    have j : LinearMap.ker π.toLinearMap ≤
        Submodule.span ℚ {y | y ∈ I ∧ y ∈ Λ ∧ Corner.limited o (2^Elimination.smallBits s s v 0) y} := by
      apply c.trans
      exact Submodule.span_mono fun y l =>
        ⟨(e y).mpr l.1.2,l.1.1,fun i => (p.bound y i).trans l.2⟩
    exact j ((e x).mp h)
  · intro i
    obtain ⟨x,hx,r⟩ := w'.belongs i
    change π x=o' i at r
    have l := w'.small i
    rw [← r] at l
    obtain ⟨y,hy,d,j⟩ := f u' x hx (fun k => (q.bound (π x) k).trans l)
    change π (x-y)=0 at d
    rw [map_sub,sub_eq_zero] at d
    exact ⟨y,hy,d.symm.trans r,fun k => (p.bound y k).trans j⟩

end WilliamsSSE.Paper.StableOrder
end
