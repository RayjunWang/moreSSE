import Paper.FieldStationary

/-! # The determinant formula for a rational stationary module -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}
variable {Ω ι : Type} [Field Ω] [CharZero Ω] {z : Ω} {A : End ℚ M} {a : ι → Ω}
variable [FiniteDimensional ℚ M]

theorem stationary_determinant [Module.IsTorsionFree ℤ M] [IsAlgClosed Ω] [Fintype ι]
    (hn : 0<N) (A u : M ≃ₗ[ℚ] M) (h : ∀ x, A (u x)=u (A x))
    (D : Submodule ℤ M) (d : D.FG) (l : Submodule.span ℚ (D:Set M)=⊤)
    (w : ∀ x ∈ D, A x ∈ D) (e : u '' station A D=station A D)
    (r : Representatives a A.toLinearMap) :
    let p := stationary_admits A u h D d l w e
    let L := r.list A.injective (p.realizes N).time_integral
    (∀ i, Allowed (L i).α ((L i).det (stationary A u h))) ∧
      (p.character N = ∑ i, xi N (L i).α ((L i).det (stationary A u h))) ∧
      (IsNilpotent (u.toLinearMap-1) → p.character N=0) := by
  intro p L
  have t := determinant_formula hn p A.injective r
  refine ⟨t.1,t.2,?_⟩
  intro q
  apply p.unipotent hn
  obtain ⟨i,c⟩ := q
  refine ⟨i,?_⟩
  have z := congrArg (restrictRing ℚ M) c
  rw [map_pow,map_sub,map_one,map_zero] at z
  exact z

end WilliamsSSE.Paper.LatticeCharacter
end
