import Paper.LatticePullback
import Paper.LatticeResolution

/-! # Finite-index inclusions with a simple quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ H] [Module.Finite ℤ H]

theorem time_zero (N : ℕ) (s : Sequence f g) (u : Carries a b f) (v : Carries b c g)
    (h : c.A=0) : b.character N=a.character N := by
  have lift (y : H) : b.A y ∈ LinearMap.range f :=
    (s.middle _).mp (by rw [v.time,h,LinearMap.zero_apply])
  let t := b.A.codRestrictOfInjective f s.inj lift
  have r (y : H) : f (t y) = b.A y := LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ _
  refine transfer (l:=1) (x:=f) (y:=t) N (finBasis ℤ H) (finBasis ℤ M) b.comm b.left
    u.time ?_ ?_ ?_ u.up
  · intro y
    apply s.inj
    rw [r,u.time,r]
  · intro y
    rw [pow_one,r]
  intro y
  apply s.inj
  rw [pow_one,r,u.time]

theorem simple_factor [Finite T] (hk : 0 < k) (hn : 0 < N) (s : Sequence f g)
    (u : Carries a b f) (v : Carries b c g) (h : Simple c) :
    b.character N=a.character N := by
  by_cases r : c.A=0
  · exact time_zero N s u v r
  have nt : Nontrivial T := by
    by_contra! tr
    exact r (LinearMap.ext (fun _ => Subsingleton.elim _ _))
  obtain ⟨n,p,q,d,j,l,y⟩ := h.resolution hk r
  exact pullback hn s u v j l y

end WilliamsSSE.Paper.LatticeCharacter
end
