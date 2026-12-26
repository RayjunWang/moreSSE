import Paper.FieldTheorem

/-! # Localization commutes with intersections and quotient images -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module
variable {M H : Type} [AddCommGroup M] [AddCommGroup H] {k N : ℕ}
  {a : System M k} {b : System H k} {f : M →ₗ[ℤ] H}

theorem localized_comap (u : Carries a b f) (R : Submodule ℤ H) :
    Localized a.A (R.comap f) = f ⁻¹' Localized b.A R := by
  ext x
  change (∃ i : ℕ, f ((a.A^i) x) ∈ R) ↔ ∃ i : ℕ, (b.A^i) (f x) ∈ R
  simp only [power_along u.time]

theorem localized_map (u : Carries a b f)
    (p : Function.Surjective a.A) (q : Function.Injective b.A)
    (L : Submodule ℤ M) :
    Localized b.A (L.map f) = f '' Localized a.A L := by
  ext y
  constructor
  · rintro ⟨i,x,t,e⟩
    have r : Function.Surjective (a.A^i) := by rw [Module.End.coe_pow];exact p.iterate i
    obtain ⟨v,rfl⟩ := r x
    refine ⟨v,⟨i,t⟩,?_⟩
    have m : Function.Injective (b.A^i) := by rw [Module.End.coe_pow];exact q.iterate i
    exact m ((power_along u.time i v).symm.trans e)
  rintro ⟨x,⟨i,t⟩,rfl⟩
  exact ⟨i,_,t,power_along u.time i x⟩

end WilliamsSSE.Paper.LatticeCharacter
end
