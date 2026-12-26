import Paper.CentralPlaces

/-! # A power basis with integral generator for a cyclic presentation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Polynomial
variable {n d : ℕ} {g : Fin n → ℤ} {R : Type} [CommRing R] {z : R}
open NumberField NumberField.InfinitePlace
variable {q : ℚ[X]} {m : ℕ} {K : Type} [Field K] [NumberField K]

theorem basis_free (a : PowerBasis ℚ K) : Free a.dim a.gen := by
  intro c e i
  have h : ∑ j, (c j:ℚ) • a.basis j=0 := by
    simpa only [a.basis_eq_pow,Algebra.smul_def,map_intCast] using e
  have v := (Fintype.linearIndependent_iff.mp a.basis.linearIndependent) _ h i
  exact_mod_cast v

theorem integral_pair {z : K} (r : Relation g z) (w : Free n z) (s : 0 < n) :
    ∃ t : 𝓞 K, Relation g t ∧ Free n t := by
  have i : IsIntegral ℤ z := by
    refine ⟨polynomial g,monic_poly g s,?_⟩
    rw [← aeval_def,← aeval_map_algebraMap ℚ]
    exact (eval_poly _).mpr r
  let t : 𝓞 K := ⟨z,i⟩
  exact ⟨t,Relation.reflect _ RingOfIntegers.coe_injective r,
    Free.reflect (algebraMap (𝓞 K) K) w⟩

theorem profile (s : 0 < n) (o : Odd n) (eqn : n+m ≤ 2*(d+1))
    (h : Irreducible ((polynomial g).map (algebraMap ℤ ℚ)))
    (c : Few g m) : Profile g d := by
  let p := (polynomial g).map (algebraMap ℤ ℚ)
  let : Fact (Irreducible p) := ⟨h⟩
  let a := AdjoinRoot.powerBasis h.ne_zero
  have r : Relation g (AdjoinRoot.root p) := root_relation (dvd_refl _)
  have t : a.dim=n := (AdjoinRoot.powerBasis_dim _).trans
    (((monic_poly g s).natDegree_map _).trans (degree_poly g s))
  have u : Module.finrank ℚ (AdjoinRoot p)=n := a.finrank.trans t
  have w : Free n (AdjoinRoot.root p) := by
    have q := basis_free a
    rw [t] at q
    exact q
  obtain ⟨z,v,j⟩ := integral_pair r w s
  exact ⟨AdjoinRoot p,_,_,z,u.symm ▸ o,places_rank (place_count c r) u eqn,v,j⟩


end WilliamsSSE.Paper.Central
end

