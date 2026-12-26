import Paper.PrimaryGenerator

/-! # Identifying the primary part of the rational scalar extension -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Primary
open Module LinearMap TensorProduct
variable {K M H T : Type} [Field K] [Algebra ℚ K]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup T] [Module ℚ T]
  {A U : End ℚ M} {B V : End ℚ H} {C W : End ℚ T}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {α : K}
variable [Module K M] [IsScalarTower ℚ K M] {u : End K M}

variable [FiniteDimensional ℚ M] [Nontrivial M]

theorem contract_surj (o : ∀ x, A x=α • x) (x : M) :
    ∃ y ∈ space (offset α A), contraction K M y=x := by
  obtain ⟨y,t,z,w⟩ := decompose (offset α A) ((1 : K) ⊗ₜ[ℚ] x)
  refine ⟨y,t,?_⟩
  have e := congrArg (contraction K M) w
  rw [map_add,contract_tmul,one_smul,Module.finrank_baseChange] at e
  obtain ⟨i,p⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R:=ℚ) (M:=M)).ne'
  rwa [p,contract_times o,add_zero] at e

def contracted (α : K) (A : End ℚ M) : space (offset α A) →ₗ[K] M :=
  (contraction K M).comp (space (offset α A)).subtype

theorem contract_iso (h : Irreducible (minpoly ℚ A)) (o : ∀ x, A x=α • x)
    (w : Algebra.adjoin ℚ ({α} : Set K)=⊤) : Function.Bijective (contracted α A) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x e
    exact Subtype.ext (separate h x.property (contract_kernel o w x.val e))
  intro x
  obtain ⟨y,q,t⟩ := contract_surj o x
  exact ⟨⟨y,q⟩,t⟩

theorem primaryDet_on_scalar (h : Irreducible (minpoly ℚ A)) (o : ∀ x, A x=α • x)
    (w : Algebra.adjoin ℚ ({α} : Set K)=⊤)
    (c : Commute A U) (p : ∀ x, U x=u x) :
    primaryDet α c=LinearMap.det u := by
  let e := LinearEquiv.ofBijective (contracted α A) (contract_iso h o w)
  symm
  exact det_conjugate (A:=piece (offset_commutes α c)) e (fun x => contract_along p x.val)

end WilliamsSSE.Paper.Primary
end
