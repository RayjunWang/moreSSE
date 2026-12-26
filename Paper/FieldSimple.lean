import Paper.FieldPlaces

/-! # The single summand on a simple quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}
variable {ι : Type} [Fintype ι] [FiniteDimensional ℚ M]
variable {L : ι → Place}

theorem Formula.trivial (hn : 0<N) (p : Measured s N v) (e : s.U=1) :
    Formula L s v := by
  constructor
  · intro i
    rw [Place.trivial _ s e]
    exact Allowed.one _
  rw [p.one e]
  symm
  apply Finset.sum_eq_zero
  intro i _
  rw [Place.trivial _ s e,xi_one hn (L i).integral]

theorem Formula.atom [Nontrivial M] (hn : 0<N) (l : Covers L s.time) (p : Measured s N v)
    (e : Function.Injective s.A) (d : Atom s) : Formula L s v := by
  obtain ⟨i,t,r⟩ := l _ (minpoly.monic (LinearMap.isIntegral s.time)) d.regular.irreducible dvd_rfl
  obtain ⟨x,h⟩ := d.scalar_formula hn e p (L i).generates (L i).nonzero (L i).integral t
  have q (j : ι) (z : j≠i) : (L j).det s=1 := (L j).absent d (fun b => z (r j b))
  constructor
  · intro j
    by_cases w : j=i
    · subst j;exact x
    rw [q j w]
    exact Allowed.one _
  rw [Finset.sum_eq_single i]
  · exact h
  · intro j _ z
    rw [q j z,xi_one hn (L j).integral]
  simp

theorem Formula.join (hn : 0<N) (p : Stable s S) {x y : SG.Vector N} (e : v=x+y)
    (u : Formula L p.first x) (w : Formula L p.last y) : Formula L s v := by
  have t (i : ι) : (L i).det s=(L i).det p.first*(L i).det p.last := p.det (L i).α
  constructor
  · intro i
    rw [t]
    exact (u.1 i).mul (w.1 i)
  rw [e,u.2,w.2,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [t,xi_mul hn (L i).integral (u.1 i) (w.1 i)]

end WilliamsSSE.Paper.LatticeCharacter
end
