import Paper.XiIntegrality

/-! # An irreducibility criterion for the time and the motion -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {K M H : Type} [Field K] [AddCommGroup M] [AddCommGroup H]
  {n m k N : ℕ} {v : SG.Vector N} {s : System M k} {r : System H k}

variable [Module K M] {u y : End K M}

def Regular (u : End K M) := ∀ p : K[X], aeval u p ≠ 0 → Function.Injective (aeval u p)

theorem Regular.irreducible [FiniteDimensional K M] [Nontrivial M] (h : Regular u) :
    Irreducible (minpoly K u) := by
  have q := LinearMap.isIntegral u
  refine (irreducible_of_monic (minpoly.monic q) (minpoly.ne_one K u)).2 ?_
  intro f g hf hg e
  rw [← hf.isUnit_iff,← hg.isUnit_iff]
  by_contra! t
  have a : aeval u f≠0 := minpoly.aeval_ne_zero_of_dvdNotUnit_minpoly q hf
    ⟨hf.ne_zero,g,t.2,e.symm⟩
  have b : aeval u g≠0 := minpoly.aeval_ne_zero_of_dvdNotUnit_minpoly q hg
    ⟨hg.ne_zero,f,t.1,by rw [mul_comm,e]⟩
  have r := congrArg (aeval u) e
  rw [minpoly.aeval,map_mul] at r
  apply b
  apply LinearMap.ext
  intro x
  apply h f a
  rw [LinearMap.zero_apply,map_zero,← Module.End.mul_apply,r,LinearMap.zero_apply]

theorem polynomial_commutes (e : Commute u y) (p : K[X]) : Commute (aeval u p) y := by
  have w : aeval u p ∈ Algebra.adjoin K ({u} : Set (End K M)) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p,rfl⟩
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute w e.symm).symm

def NoSubspace (u : End K M) :=
  ∀ S : Submodule K M, (∀ x ∈ S, u x ∈ S) → S=⊥ ∨ S=⊤

theorem NoSubspace.regular (h : NoSubspace u) : Regular u := by
  intro p e
  have t (x : M) (q : x ∈ LinearMap.ker (aeval u p)) :
      u x ∈ LinearMap.ker (aeval u p) := by
    rw [LinearMap.mem_ker] at q ⊢
    rw [← Module.End.mul_apply,(polynomial_commutes (Commute.refl u) p).eq,
      Module.End.mul_apply,q,map_zero]
  rcases h _ t with g|g
  · exact LinearMap.ker_eq_bot.mp g
  exact (e (LinearMap.ker_eq_top.mp g)).elim

end WilliamsSSE.Paper.LatticeCharacter
end
