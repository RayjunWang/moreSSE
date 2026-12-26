import Paper.FieldAction

/-! # The projected determinant on one simple rational factor -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}

variable [Field K] [NumberField K] [FiniteDimensional ℚ M] [Nontrivial M] {α : K}

theorem Atom.scalar_formula (d : Atom s) (hn : 0<N) (e : Function.Injective s.A)
    (p : Measured s N v) (w : Algebra.adjoin ℚ ({α} : Set K)=⊤)
    (z : α≠0) (g : IsIntegral ℤ α) (t : minpoly ℚ α=minpoly ℚ s.time) :
    Allowed α (Primary.primaryDet α s.commute_up) ∧
      v=xi N α (Primary.primaryDet α s.commute_up) := by
  obtain ⟨_,u,y,o,l,r⟩ := field_action w (Algebra.IsIntegral.isIntegral α) t
  have : Module.IsTorsionFree ℤ M := rational_free _
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have a : Irreducible (minpoly ℚ s.time) := d.regular.irreducible
  rw [Primary.primaryDet_on_scalar a o w s.commute_up (u:=u) l]
  exact p.simple_scalar hn z g o l r (d.simple_up e o l) (d.simple_down e o r)

end WilliamsSSE.Paper.LatticeCharacter
end
