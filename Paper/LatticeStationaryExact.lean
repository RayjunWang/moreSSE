import Paper.LatticeStationaryStable

/-! # The stationary lemma with only the stated forward invariance hypotheses -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module
variable {M H : Type} [AddCommGroup M] [AddCommGroup H] {k N : ℕ}
  {a : System M k} {b : System H k} {f : M →ₗ[ℤ] H}
variable [Module ℚ M] [FiniteDimensional ℚ M] {W : Submodule ℚ M}

theorem stationary_additive (hn : 0<N)
    (A u : M ≃ₗ[ℚ] M) (h : ∀ x, A (u x)=u (A x))
    (L : Submodule ℤ M) (d : L.FG) (l : Submodule.span ℚ (L:Set M)=⊤)
    (w : ∀ x ∈ L, A x ∈ L) (e : u '' station A L=station A L)
    (t : ∀ x ∈ W, A x ∈ W) (s : ∀ x ∈ W, u x ∈ W) :
    letI : Module.IsTorsionFree ℤ M := rational_free _
    letI : Module.IsTorsionFree ℤ W := rational_free _
    letI : Module.IsTorsionFree ℤ (M ⧸ W) := rational_free _
    let p := stationary_admits A u h L d l w e
    let q := stationary_stable A u h t s
    let r := forget_exact (sub_exact W)
    p.character N = (p.preimage q.incl r.inj).character N + (p.image q.out r.onto).character N := by
  let : Module.IsTorsionFree ℤ M := rational_free _
  let : Module.IsTorsionFree ℤ W := rational_free _
  let : Module.IsTorsionFree ℤ (M ⧸ W) := rational_free _
  intro p q r
  exact Admits.on_exact hn r q.incl q.out p

omit [FiniteDimensional ℚ M] in
theorem stationary_independent (hn : 0<N)
    (A u : M ≃ₗ[ℚ] M) (h : ∀ x, A (u x)=u (A x))
    (L R : Submodule ℤ M) (d : L.FG) (l : Submodule.span ℚ (L:Set M)=⊤)
    (w : ∀ x ∈ L, A x ∈ L) (e : u '' station A L=station A L)
    (d' : R.FG) (l' : Submodule.span ℚ (R:Set M)=⊤)
    (w' : ∀ x ∈ R, A x ∈ R) (e' : u '' station A R=station A R) :
    letI : Module.IsTorsionFree ℤ M := rational_free _
    (stationary_admits A u h L d l w e).character N =
      (stationary_admits A u h R d' l' w' e').character N := by
  let : Module.IsTorsionFree ℤ M := rational_free _
  exact Admits.independent hn (stationary_admits A u h L d l w e)
    (stationary_admits A u h R d' l' w' e')

end WilliamsSSE.Paper.LatticeCharacter
end
