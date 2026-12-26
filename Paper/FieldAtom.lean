import Paper.FieldFactors

/-! # Simplicity of the two motions over the time field -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}
variable [FiniteDimensional ℚ M]
variable [Field K] [Algebra ℚ K] [Module K M] [IsScalarTower ℚ K M]
  {α : K} {u w : End K M}

omit [FiniteDimensional ℚ M] in
theorem Atom.in_field (p : Atom s) {D : Submodule K M} (o : ∀ x, s.A x=α • x)
    (q : ∀ x ∈ D, s.U x ∈ D) (r : ∀ x ∈ D, s.V x ∈ D) :
    D=⊥ ∨ D=⊤ := by
  have l : Stable s (D.restrictScalars ℚ) :=
    ⟨fun x h => by rw [o];exact D.smul_mem α h,fun x h => q x h,fun x h => r x h⟩
  rcases p _ l with t|t
  · left
    apply Submodule.restrictScalars_injective ℚ K M
    simpa using t
  right
  apply Submodule.restrictScalars_injective ℚ K M
  simpa using t

theorem Atom.simple_up (p : Atom s) (h : Function.Injective s.A) (o : ∀ x, s.A x=α • x)
    (y : ∀ x, s.U x=u x) : NoSubspace u := by
  intro D q
  have r : ∀ x ∈ D, s.U x ∈ D := fun x t => by rw [y];exact q x t
  apply p.in_field o r
  intro x t
  apply preimage_mem (S:=D.restrictScalars ℚ) (A:=s.up) (System.up_inj h) r
  change s.U (s.V x) ∈ D
  rw [← Module.End.mul_apply,s.right,scalar_clock o]
  exact D.smul_mem _ t

theorem Atom.simple_down (p : Atom s) (h : Function.Injective s.A) (o : ∀ x, s.A x=α • x)
    (y : ∀ x, s.V x=w x) : NoSubspace w := by
  intro D q
  have r : ∀ x ∈ D, s.V x ∈ D := fun x t => by rw [y];exact q x t
  apply p.in_field o _ r
  intro x t
  apply preimage_mem (S:=D.restrictScalars ℚ) (A:=s.down) (System.down_inj h) r
  change s.V (s.U x) ∈ D
  rw [← Module.End.mul_apply,s.left,scalar_clock o]
  exact D.smul_mem _ t

end WilliamsSSE.Paper.LatticeCharacter
end
