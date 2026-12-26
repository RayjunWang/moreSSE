import Paper.QuotientCover

/-! # Bounding products by multiplying bounded integral representatives upstairs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open WilliamsSSE.Lattice WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Algebra ℚ E] [Ring F] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {π : E →ₐ[ℚ] F} {I : Ideal E}
  {s m r b n h u H v B i j ℓ : ℕ} {o : Basis (Fin s) ℚ E} {o' : Basis (Fin n) ℚ F}
  {a : Gauge E} {g : Gauge F} {D : Fin s → Dual ℚ F} {x y : E}

variable {M T k t : ℕ}

theorem image_limited (p : Peak a o.coord) (q : Peak g D)
    (w : Equations Λ.toAddSubgroup a M (pullTests D π)) (u : Forms.Fits M v)
    (w' : SmallBasis (imageRing Λ π).toAddSubgroup g H o') (u' : Forms.Fits H k)
    (b : Forms.Fits B t) (l : Corner.limited o B x) :
    Corner.limited o' (2^coeffBits n k (v+t)) (π x) := by
  have r : g (π x) ≤ ((M*B:ℕ):ℚ) := by
    rw [Nat.cast_mul]
    exact (image_height q w x).trans
      (mul_le_mul_of_nonneg_left (p.le (by positivity) l) (Nat.cast_nonneg _))
  exact coefficients (image_norm q w) w' u' r (u.mul b)

theorem image_table (p : Peak a o.coord) (q : Peak g D)
    (w : Equations Λ.toAddSubgroup a M (pullTests D π)) (u : Forms.Fits M v)
    (w' : SmallBasis (imageRing Λ π).toAddSubgroup g H o') (u' : Forms.Fits H k)
    (l : Corner.SectionSize Λ o o' π.toRingHom T) (b : Forms.Fits T t)
    (z : Forms.ProductBound o r) (c : Forms.Fits r h) :
    Forms.ProductBound o' (2^coeffBits n k (v+Corner.mulBits s h t t)) := by
  intro i j
  obtain ⟨x,_,ux,hx⟩ := l i
  obtain ⟨y,_,uy,hy⟩ := l j
  change π x=_ at ux
  change π y=_ at uy
  rw [← ux,← uy,← map_mul]
  exact image_limited p q w u w' u' (Corner.mul_bits s c b b) (Corner.mul_size z hx hy)

end WilliamsSSE.Paper.StableOrder
end
