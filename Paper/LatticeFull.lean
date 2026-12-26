import Paper.LatticeIndex
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Equivariant inclusions that are isomorphisms over the rationals -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}

theorem Carries.range (h : Carries a b f) : Invariant b (LinearMap.range f) := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,h.time x⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,h.up x⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨_,h.down x⟩

theorem range_sequence (h : Function.Injective f) : Sequence f (LinearMap.range f).mkQ := by
  refine ⟨h,(LinearMap.range f).mkQ_surjective,?_⟩
  intro y
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

theorem finite_quotient [Module.Finite ℤ H] {L : Submodule ℤ H}
    (h : ∀ y : H, ∃ d : ℤ, d≠0 ∧ d • y ∈ L) : Finite (H ⧸ L) := by
  apply Module.finite_of_fg_torsion
  intro z
  obtain ⟨y,rfl⟩ := L.mkQ_surjective z
  obtain ⟨d,p,q⟩ := h y
  refine ⟨⟨d,mem_nonZeroDivisors_of_ne_zero p⟩,?_⟩
  change d • L.mkQ y=0
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact q

theorem Carries.cover [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ H] [Module.Finite ℤ H]
    (h : Carries a b f) (hk : 0 < k) (hn : 0 < N)
    (x : Function.Injective f) (z : ∀ y : H, ∃ d : ℤ, d≠0 ∧ d • y ∈ LinearMap.range f) :
    b.character N=a.character N := by
  have t := finite_quotient z
  exact finite_index hk hn (range_sequence x) h h.range.out

end WilliamsSSE.Paper.LatticeCharacter
end
