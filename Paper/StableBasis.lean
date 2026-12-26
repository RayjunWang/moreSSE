import Paper.StableShort
import Paper.CornerRealizes

/-! # Short lattice bases and explicit bounds on rational coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] {a : Gauge V}
  {L : AddSubgroup V} {H s r u B b : ℕ} {o : Basis (Fin s) ℚ V}

def discrete (L : AddSubgroup V) (a : Gauge V) :=
  Regular L (fun _ : Empty => (0 : Endo V)) 0 a

theorem from_span [FiniteDimensional ℚ V] (q : finrank ℚ V=s)
    (z : discrete L a) (w : short L a H=⊤) :
    ∃ b : Basis (Fin s) ℚ V, Forms.chosen L (s*H) a b := by
  let T := fun _ : Empty => (0 : Endo V)
  have h : Model L T := by
    refine ⟨top_unique ?_,fun i => i.elim⟩
    rw [← w]
    exact Submodule.span_mono fun _ v => v.1
  exact Forms.choose q h (H:=H) (C:=0) ⟨z,w⟩ le_rfl

def coeffBits (s r u : ℕ) := 1+Forms.gridBits s r*s+u

theorem coefficients (z : discrete L a) (p : SmallBasis L a H o)
    (h : Forms.Fits H r) {x : V} (g : a x ≤ B) (e : Forms.Fits B u) (i : Fin s) :
    |o.repr x i| ≤ ((2^coeffBits s r u:ℕ):ℚ) := by
  have j := coordinate (scale_grid s H) p z x i
  rw [Fintype.card_fin] at j
  have w := j.trans (mul_le_mul_of_nonneg_left g (by positivity))
  have t : 2*(gap s H)^s*B ≤ 2^coeffBits s r u :=
    (Forms.twoBit.mul ((Forms.grid_size s h).pow s)).mul e
  exact w.trans (by exact_mod_cast t)

end WilliamsSSE.Paper.StableOrder
end
