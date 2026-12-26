import Paper.OrderTargetIndependent
import Paper.QuotientClock

/-! # Instantiating the finite output algorithm in the trace quotient -/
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

def boxBound (o : Basis (Fin s) ℚ E) :=
  Corner.cap s (height (table o)) (height (vec o 1)) (2^coverBits s (height (table o))) (s+1)

def result (o : Basis (Fin s) ℚ E) (π : E →ₐ[ℚ] F)
    (c : Basis (Fin n) ℚ F) (J : F →ₗ[ℚ] E) (z y : E) : List (Vec s) :=
  finiteCodes (boxBound o) (vec o 1) (lin o c π.toLinearMap) (left o y)
    (lin c o J) (left c (π z))
    (values (Local.coeff c (π z)) (denom (vec c (π y))) (height (table c))
      (model c (fullBasis c)) (vec c 1))

theorem image_central (a : Central Λ z) (p : Function.Surjective π) :
    Central (imageRing Λ π) (π z) := by
  refine ⟨⟨z,a.mem,rfl⟩,?_,a.unit.map π⟩
  intro x
  obtain ⟨r,rfl⟩ := p x
  exact (a.comm r).map π

theorem reduced_codes [FiniteDimensional ℚ E] [FiniteDimensional ℚ F] [I.IsTwoSided]
    (a : Central Λ z) (u : Forms.Integral Λ.toAddSubgroup o)
    (q : WilliamsSSE.Order.Reduction π 1 (regular E)) (i : ∀ x, x ∈ I ↔ π x=0)
    (p : Reduced Λ π I o c (height (table o)))
    (e : z*y=1) (j : Section Λ (imageRing Λ π) π J) :
    ∃ T : List (ringAt a)ˣ, AllImages T ∧ T.map (enc o) = result o π c J z y := by
  have nil := vanish q i ((Module.finrank_eq_card_basis o).trans (Fintype.card_fin s))
  have w := project_clock a.comm ⟨y,(a.comm y).eq.symm.trans e⟩ a.mem i nil
  have g := Corner.universal w (fun x => (i x).mp) u (product o) p.cover
    (whole a) (limited_auto o 1)
  have b := image_central a q.onto
  have k := input b p.integral (fun _ h => q.perfect h)
    (y:=π y) (by rw [← map_mul,e,map_one])
  obtain ⟨L,h,t⟩ := generators b p.integral k
  obtain ⟨T,hT,tT⟩ := finite_spec a b w u p.integral i nil g j e L h
  change L.map (enc c) = _ at t
  rw [t] at tT
  exact ⟨T,hT,tT⟩

end WilliamsSSE.Paper.OrderLocalization
end
