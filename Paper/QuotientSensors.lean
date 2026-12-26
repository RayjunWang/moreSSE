import Paper.QuotientCoord

/-! # The trace equations descend and separate the quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open WilliamsSSE.Lattice WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Algebra ℚ E] [Ring F] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {π : E →ₐ[ℚ] F} {I : Ideal E}
  {s m r b n h u H v B i j ℓ : ℕ} {o : Basis (Fin s) ℚ E} {o' : Basis (Fin n) ℚ F}
  {a : Gauge E} {g : Gauge F} {D : Fin s → Dual ℚ F} {x y : E}

def pullTests (D : Fin s → Dual ℚ F) (π : E →ₐ[ℚ] F) :=
  fun i => (D i).comp π.toLinearMap

theorem descend (w : Reduction π 1 (regular E)) (p : Peak a o.coord)
    (z : Forms.Integral Λ.toAddSubgroup o) (t : Forms.ProductBound o r) :
    ∃ (D : Fin s → Dual ℚ F) (g : Gauge F), Peak g D ∧
      Equations Λ.toAddSubgroup a (s*Forms.trCap s r) (pullTests D π) := by
  choose f u using fun j => w.factor (i:=RingHom.id E) (s:=1) (o j)
  have v (x : F) (q : ∀ i, f i x=0) : x=0 := by
    obtain ⟨y,rfl⟩ := w.onto x
    apply (w.zero y).mpr
    exact test_basis _ o _ fun j => (u j y).symm.trans (q j)
  obtain ⟨g,l⟩ := peak (f:=f) v
  refine ⟨f,g,l,?_,?_⟩
  · intro i x hx
    change ∃ z : ℤ, f i (π x)=z
    rw [u,RingHom.id_apply,one_mul]
    exact Forms.trace_integer z (Λ.mul_mem hx (z.1 i))
  · intro i x
    change |f i (π x)| ≤ _
    rw [u,RingHom.id_apply,one_mul]
    exact trace_bound p t i x

end WilliamsSSE.Paper.StableOrder
end
