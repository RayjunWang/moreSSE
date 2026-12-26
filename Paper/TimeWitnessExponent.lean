import Paper.TimeWitness

/-! # A uniform polynomial for the exponent in the orbit theorem -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Witness
open Williams.PositiveDelay Matrix
open ShortLag (digits)
open Machine.Binary
variable {m n k l a b t r d : ℕ}

theorem orbit_at (x : OrbitInput) (e : orbitSize x ≤ r) :
    reachesCone x ↔
      ∃ k, digits k ≤ Orbit.polynomial r r r + 1 ∧ 0 ≤ ints x.1.2 ^ k *ᵥ x.2 := by
  constructor
  · intro t
    have h : Fintype.card (Fin x.1.1) ≤ r :=
      (ShortLag.order x.1).trans (le_trans (Nat.le_add_right ..) e)
    refine ⟨_,?_,(orbit_input x e).deadline t⟩
    exact (width_of (Orbit.stop_bits ..)).trans
      (Nat.succ_le_succ (Orbit.polynomial_bound_mono h le_rfl le_rfl))
  · rintro ⟨k,_,v⟩
    exact ⟨k,v⟩

theorem orbit :
    ∃ P : Polynomial ℕ, ∀ x : OrbitInput, ∀ r ≥ orbitSize x, reachesCone x ↔
      ∃ k, digits k ≤ P.eval r ∧ 0 ≤ ints x.1.2 ^ k *ᵥ x.2 := by
  obtain ⟨P,b⟩ := (Orbit.polynomial_polynomial Costed.index Costed.index Costed.index).add
    (Costed.const 1)
  refine ⟨P,fun x r e => ?_⟩
  constructor
  · intro u
    obtain ⟨k,v,w⟩ := (orbit_at x e).mp u
    exact ⟨k,v.trans (b r),w⟩
  · rintro ⟨k,_,v⟩
    exact ⟨k,v⟩

end WilliamsSSE.Paper.Fast.Witness
end
