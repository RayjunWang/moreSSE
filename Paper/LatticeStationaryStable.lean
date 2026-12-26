import Paper.LatticeLocalization

/-! # An invariant rational subspace for two commuting automorphisms -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module
variable {M H : Type} [AddCommGroup M] [AddCommGroup H] {k N : ℕ}
  {a : System M k} {b : System H k} {f : M →ₗ[ℤ] H}
variable [Module ℚ M] [FiniteDimensional ℚ M] {W : Submodule ℚ M}

theorem inverse_preserves (u : M ≃ₗ[ℚ] M) (p : ∀ x ∈ W, u x ∈ W) :
    ∀ x ∈ W, u.symm x ∈ W := by
  let g := u.toLinearMap.restrict (p:=W) (q:=W) (fun {x} h => p x h)
  have t : Function.Injective g :=
    fun x y h => Subtype.ext (u.injective (congrArg Subtype.val h))
  intro x hx
  obtain ⟨y,h⟩ := LinearMap.surjective_of_injective t ⟨x,hx⟩
  have r : u y.val=x := congrArg Subtype.val h
  rw [← r,u.symm_apply_apply]
  exact y.property

theorem stationary_stable (A u : M ≃ₗ[ℚ] M) (h : ∀ x, A (u x)=u (A x))
    (t : ∀ x ∈ W, A x ∈ W) (w : ∀ x ∈ W, u x ∈ W) :
    Stable (stationary A u h) W :=
  ⟨fun {x} => t x,fun {x} => w x,fun {x} => inverse_preserves u w x⟩

theorem stationary_localizations (A u : M ≃ₗ[ℚ] M) (h : ∀ x, A (u x)=u (A x))
    (L : Submodule ℤ M) (p : Stable (stationary A u h) W) :
    Localized p.first.A (L.comap (W.subtype.restrictScalars ℤ)) =
      W.subtype ⁻¹' station A L ∧
    Localized p.last.A (L.map (W.mkQ.restrictScalars ℤ)) =
      W.mkQ '' station A L := by
  rw [localized_comap p.incl,localized_map p.out A.surjective (p.last_inj A.injective),
    ← localized_station]
  exact ⟨rfl,rfl⟩

end WilliamsSSE.Paper.LatticeCharacter
end
