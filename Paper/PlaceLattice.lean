import Paper.PlaceFiniteOrder

/-! # Injection of the ordered automorphism group into the unit lattice -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable [ir : Fact (Irreducible (poly A))] [NeZero n]

scoped instance commutative {b : Bool} : CommGroup (group A b) where
  __ := (inferInstance : Group (group A b))
  mul_comm x y := injective (by rw [map_mul,map_mul,mul_comm])

def logarithm (A : Mat n n) [Fact (Irreducible (poly A))] :
    group A true →* Multiplicative (Log (FieldOf A)) :=
  (discard (FieldOf A)).comp (embedding A true)

theorem finite_of_kernel {x : group A true} (e : x ∈ (logarithm A).ker) :
    IsOfFinOrder x := by
  let K := FieldOf A
  let : Module ℤ (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)) :=
    AddCommGroup.toIntModule (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))
  have z : (QuotientGroup.mk (embedding A true x) :
      (𝓞 K)ˣ ⧸ NumberField.Units.torsion K) = 1 := by
    apply Additive.ofMul.injective
    apply (NumberField.Units.basisModTorsion K).equivFun.injective
    exact (congrArg Multiplicative.toAdd e).trans
      (map_zero (NumberField.Units.basisModTorsion K).equivFun).symm
  have t := (QuotientGroup.eq_one_iff _).mp z
  rw [NumberField.Units.torsion,CommGroup.mem_torsion] at t
  obtain ⟨k,h,w⟩ := t.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,h,injective (by rw [map_pow,w,map_one])⟩

theorem faithful (a : IsUnit (ints A)) : Function.Injective (logarithm A) := by
  intro x y h
  apply div_eq_one.mp
  apply torsion_free a
  apply finite_of_kernel
  rw [MonoidHom.mem_ker,_root_.map_div,h,div_eq_one]

open NumberField.InfinitePlace

def realRoots (A : Mat n n) := ((poly A).aroots ℝ).toFinset

omit [NeZero n] in
theorem root_bound :
    nrRealPlaces (FieldOf A) ≤ (realRoots A).card := by
  classical
  let T := {φ : FieldOf A →+* ℂ // ComplexEmbedding.IsReal φ}
  let t (φ : T) := φ.property.embedding (AdjoinRoot.root (poly A))
  have mem (a : T) : t a ∈ realRoots A := by
    rw [realRoots,Multiset.mem_toFinset,mem_aroots]
    refine ⟨ir.out.ne_zero,?_⟩
    exact AdjoinRoot.aeval_algHom_eq_zero (poly A)
      (a.property.embedding.toRatAlgHom)
  let f (i : T) : ↥(realRoots A) := ⟨_,mem i⟩
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    apply AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _)
    rw [← a.property.coe_embedding_apply,← b.property.coe_embedding_apply]
    exact congrArg Complex.ofReal (congrArg Subtype.val e)
  rw [← card_real_embeddings,← Fintype.card_coe]
  exact Fintype.card_le_of_injective _ inj

def limit (A : Mat n n) := (n+(realRoots A).card)/2-1

omit [NeZero n] in
theorem unit_bound : Module.finrank ℤ (Log (FieldOf A)) ≤ limit A := by
  rw [log_dimension,NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  have s := root_bound (A:=A)
  have e := card_add_two_mul_card_eq_rank (FieldOf A)
  rw [degree] at e
  unfold limit
  omega

end WilliamsSSE.Paper.Central.Criteria
end
