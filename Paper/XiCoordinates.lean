import Paper.XiReduced
import Paper.LatticeRaise

/-! # Realizing an integral matrix in a field basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {K R ι : Type} [Field K] [CommRing R] [Fintype ι] [DecidableEq ι]
  {n m k N i j : ℕ} {a b c d : 𝓞 K}
open Matrix
variable {C D : Matrix ι ι R}
variable {M : Type} [AddCommGroup M] [Module K M]
  {u : End K M} {s : System M k} {v : SG.Vector N}
  {p : Basis ι K M} {X : Matrix ι ι (𝓞 K)}

def entries (K ι : Type) [Field K] : (ι → 𝓞 K) →ₗ[ℤ] (ι → K) :=
  LinearMap.pi fun i => (inclusion K).comp (LinearMap.proj i)

def latticeMap (p : Basis ι K M) : (ι → 𝓞 K) →ₗ[ℤ] M :=
  (p.equivFun.symm.toLinearMap.restrictScalars ℤ).comp (entries K ι)

omit [DecidableEq ι] in
theorem coordinates (p : Basis ι K M) (x : ι → 𝓞 K) :
    p.equivFun (latticeMap p x) = entries K ι x :=
  p.equivFun.apply_symm_apply _

omit [DecidableEq ι] in
theorem lattice_inj (p : Basis ι K M) : Function.Injective (latticeMap p) := by
  intro x y e
  have h := congrArg p.equivFun e
  rw [coordinates,coordinates] at h
  exact funext fun i => inclusion_inj K (congrFun h i)

omit [Fintype ι] in
theorem entries_single (i : ι) (x : 𝓞 K) :
    entries K ι (Pi.single i x) = Pi.single i (inclusion K x) := by
  funext j
  change inclusion K ((Pi.single i x : ι → 𝓞 K) j)=_
  by_cases h : j=i
  · rw [h,Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

theorem entries_full [NumberField K] : Full (entries K ι) := by
  intro x
  have u (i : ι) : (Pi.single i (x i) : ι → K) ∈ hull (LinearMap.range (entries K ι)) := by
    obtain ⟨d,e,y,t⟩ := inclusion_full K (x i)
    refine ⟨d,e,Pi.single i y,?_⟩
    rw [entries_single,t]
    ext j
    by_cases q : j=i
    · simp [q]
    simp [q]
  have h := (hull (LinearMap.range (entries K ι))).sum_mem (t:=Finset.univ) (fun i _ => u i)
  have r : (∑ i, (Pi.single i (x i) : ι → K)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [r] at h
  exact h

theorem lattice_full [NumberField K] (p : Basis ι K M) : Full (latticeMap p) := by
  intro x
  obtain ⟨d,e,y,t⟩ := entries_full (p.equivFun x)
  refine ⟨d,e,y,p.equivFun.injective ?_⟩
  rw [coordinates,t,map_zsmul]

end WilliamsSSE.Paper.LatticeCharacter
end
