import Paper.ArrowRebase

/-!
# Descent to realized isomorphisms, inverses and identities
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PresentationArrow
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence Williams.Congruence.Slots
open WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ} {k : ℕ}
  {P Q T : Matrix I I Z}

namespace Arrow

theorem comp_iso (a : Arrow e P Q) (b : Arrow e Q T) :
    (a.comp b).iso = a.iso.trans b.iso := LinearEquiv.ext (a.comp_descend b)

theorem back_iso (a : Arrow e P Q) : a.back.iso = a.iso.symm := by
  apply LinearEquiv.ext
  intro x
  apply a.iso.injective
  exact (a.recover x).trans (a.iso.apply_symm_apply x).symm

theorem unique (g : Coker P ≃ₗ[Z] Coker Q) (h : 0 < k)
    {x : Frame k e P} {y : Frame k e Q} (s : x.Matches y) (hn : Q.det ≠ 0)
    (realized : ∃ a : Arrow e P Q, a.iso = g) :
    ∃! w : Obstruction.Kernel h, ∀ a : Arrow e P Q, a.iso = g → a.charge h s = w := by
  obtain ⟨a,rfl⟩ := realized
  exact ⟨a.charge h s,fun b hb => b.invariant a h s hn hb,fun _ hw => (hw a rfl).symm⟩

theorem at_identity (a : Arrow e P P) (h : 0 < k) (x : Frame k e P)
    (hn : P.det ≠ 0) (id : a.iso = LinearEquiv.refl Z (Coker P)) :
    a.charge h x.refl = 0 := by
  have t : (a.comp a).iso = a.iso := by rw [comp_iso,id]; rfl
  have g := (a.additive a h x.refl x.refl).symm.trans ((a.comp a).invariant a h x.refl hn t)
  exact add_left_cancel (g.trans (add_zero _).symm)

end Arrow

end WilliamsSSE.Paper.PresentationArrow
end
