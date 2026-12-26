import Paper.QuotientProduct

/-! # All quotient and section bounds are polynomial in ambient presentation sizes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open WilliamsSSE.Lattice WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Algebra ℚ E] [Ring F] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {π : E →ₐ[ℚ] F} {I : Ideal E}
  {s m r b n h u H v B i j ℓ : ℕ} {o : Basis (Fin s) ℚ E} {o' : Basis (Fin n) ℚ F}
  {a : Gauge E} {g : Gauge F} {D : Fin s → Dual ℚ F} {x y : E}

def sensorBits (s h : ℕ) := s+Forms.traceBits s h
def coverBits (s h : ℕ) := Elimination.smallBits s s (sensorBits s h) 0
def qBasisBits (s n h : ℕ) := n+sensorBits s h
def sectionBits (s n h : ℕ) := Elimination.liftBits s s (sensorBits s h) 0 (qBasisBits s n h)
def imageBits (s n h b : ℕ) :=
  coeffBits n (qBasisBits s n h) (sensorBits s h+b)
def qTableBits (s n h : ℕ) :=
  imageBits s n h (Corner.mulBits s h (sectionBits s n h) (sectionBits s n h))

structure Reduced (Λ : Subring E) (π : E →ₐ[ℚ] F) (I : Ideal E)
    (o : Basis (Fin s) ℚ E) (o' : Basis (Fin n) ℚ F) (h : ℕ) : Prop where
  integral : Forms.Integral (imageRing Λ π).toAddSubgroup o'
  cover : Corner.Cover Λ o (2^coverBits s h) I
  section_bound : Corner.SectionSize Λ o o' π.toRingHom (2^sectionBits s n h)
  product : Forms.ProductBound o' (2^qTableBits s n h)
  limit : ∀ {x : E} {b : ℕ}, Corner.limited o (2^b) x →
    Corner.limited o' (2^imageBits s n h b) (π x)

theorem reduce_basis [FiniteDimensional ℚ E] [FiniteDimensional ℚ F]
    (w : Reduction π 1 (regular E)) (z : Forms.Integral Λ.toAddSubgroup o)
    (r : Forms.ProductBound o (2^h)) (e : ∀ x, x ∈ I ↔ π x=0)
    (d : finrank ℚ F=n) :
    ∃ o' : Basis (Fin n) ℚ F, Reduced Λ π I o o' h := by
  obtain ⟨a,p⟩ := coord_norm o
  obtain ⟨D,g,q,f⟩ := descend w p z r
  have u : Forms.Fits (2^h) h := le_rfl
  have t : Forms.Fits (s*Forms.trCap s (2^h)) (sensorBits s h) :=
    (Forms.count s).mul ((Forms.count s).mul ((Forms.count s).mul (u.mul u)))
  have t' := (Forms.count n).mul t
  obtain ⟨o',z',k⟩ := from_span d (image_norm q f)
    (image_span q f w.onto (coord_small p z))
  obtain ⟨c,l⟩ := cover_section p z e q f t k t'
  have y : Forms.Fits (2^sectionBits s n h) (sectionBits s n h) := le_rfl
  exact ⟨o',z',c,l,image_table p q f t k t' l y r u,
    fun {x b} => image_limited p q f t k t' (B:=2^b) (t:=b) le_rfl⟩

end WilliamsSSE.Paper.StableOrder
end
