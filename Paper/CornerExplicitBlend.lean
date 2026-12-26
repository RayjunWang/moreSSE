import Paper.CornerSmallFactors

/-!
# The convex representation consists of actual two-sided rational factors
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f z : E} {π : E →+* F} {h m k : ℕ}
variable [Algebra ℚ E] {s : ℕ} {o : Basis (Fin s) ℚ E}
  {S : Type} [AddCommGroup S]

def ConvexLoops (Λ : Subring E) (o : Basis (Fin s) ℚ E) (e : E)
    (d : ℕ) (χ : E → S) (x : E) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (c : T → ℚ) (u : T → Fraction e e),
    (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = 1 ∧
    (∀ i, Small Λ o d χ (u i)) ∧ (∑ i, c i • (u i).forward) = x

theorem Mixture.loops {d : ℕ} {χ : E → S} {x : E}
    (h : Mixture (Atom Λ o e d χ) x) : ConvexLoops Λ o e d χ x := by
  obtain ⟨T,f,c,a,p,q,r,z⟩ := h
  unfold Atom at r
  choose u b y using r
  exact ⟨T,f,c,u,p,q,b,by simp only [y,z]⟩

def InCorner (Λ : Subring E) (e x : E) : Prop := ∃ t ∈ Λ, e*t*e=x

omit [Algebra ℚ E] in
theorem in_integral_corner {x : E} (b : Arrow e e x) (w : x ∈ Λ) : InCorner Λ e x :=
  ⟨x,w,by rw [b.src,b.dst]⟩

end WilliamsSSE.Paper.Corner
end
