import Paper.XiIrreducible
import Mathlib.RingTheory.AdjoinRoot

/-! # An invariant-subspace-free operator as a regular representation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {K M H : Type} [Field K] [AddCommGroup M] [AddCommGroup H]
  {n m k N : ℕ} {v : SG.Vector N} {s : System M k} {r : System H k}
variable [Module K M] {u : End K M} {E : Type} [Field E] [Algebra K E]

def cyclic (f : E →ₐ[K] End K M) (x : M) : E →ₗ[K] M where
  toFun a := f a x
  map_add' a b := by rw [map_add,LinearMap.add_apply]
  map_smul' k a := by rw [map_smul];rfl

theorem cyclic_inj (f : E →ₐ[K] End K M) {x : M} (hx : x≠0) :
    Function.Injective (cyclic f x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  by_contra q
  apply hx
  have g := congrArg (f a⁻¹) (show f a x=0 from h)
  rwa [← Module.End.mul_apply,← map_mul,inv_mul_cancel₀ q,map_one,Module.End.one_apply,
    map_zero] at g

theorem cyclic_surj (p : NoSubspace u) (f : E →ₐ[K] End K M) {a : E} (g : f a=u)
    {x : M} (hx : x≠0) : Function.Surjective (cyclic f x) := by
  have w : cyclic f x 1=x := by change f 1 x=x;rw [map_one];rfl
  have t (v : M) (h : v ∈ LinearMap.range (cyclic f x)) :
      u v ∈ LinearMap.range (cyclic f x) := by
    obtain ⟨b,rfl⟩ := h
    refine ⟨a*b,?_⟩
    change f (a*b) x=u (f b x)
    rw [map_mul,g];rfl
  rcases p _ t with q|q
  · exact (hx (w.symm.trans (DFunLike.congr_fun (LinearMap.range_eq_bot.mp q) 1))).elim
  exact LinearMap.range_eq_top.mp q

theorem NoSubspace.power [FiniteDimensional K M] [Nontrivial M] (p : NoSubspace u) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (b : PowerBasis K L)
      (e : L ≃ₗ[K] M), minpoly K b.gen=minpoly K u ∧
      ∀ x, e (b.gen*x)=u (e x) := by
  let L := AdjoinRoot (minpoly K u)
  have : Fact (Irreducible (minpoly K u)) := ⟨p.regular.irreducible⟩
  have m := minpoly.monic (LinearMap.isIntegral u)
  let b := AdjoinRoot.powerBasis m.ne_zero
  have a : minpoly K b.gen=minpoly K u := AdjoinRoot.minpoly_powerBasis_gen_of_monic m
  let f := b.lift u (by rw [a,minpoly.aeval])
  have g : f b.gen=u := b.lift_gen _ _
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  let e := LinearEquiv.ofBijective (cyclic f x) ⟨cyclic_inj f hx,cyclic_surj p f g hx⟩
  refine ⟨L,inferInstance,inferInstance,b,e,a,?_⟩
  intro y
  change f (b.gen*y) x=u (f y x)
  rw [map_mul,g];rfl

end WilliamsSSE.Paper.LatticeCharacter
end
