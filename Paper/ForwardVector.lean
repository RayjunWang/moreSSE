import Paper.ObstructionLaws

/-! # Reversing the stationary and periodic actions together -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forward
open Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat Chain)
open Periods Orbits Stationary Decoration
variable {m n l N K : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l}
  {g : D A ≃ₗ[ℤ] D B} {f : D B ≃ₗ[ℤ] D C}

theorem back (s : StationaryIso g) : StationaryIso g.symm := by
  intro z
  apply g.injective
  rw [g.apply_symm_apply,s,g.apply_symm_apply]

theorem ordered (s : Ordered g) : Ordered g.symm := by
  refine ⟨back (g:=g) s.1,fun z => ?_⟩
  simpa only [g.apply_symm_apply] using (s.2 (g.symm z)).symm

theorem cost_identity (A : Mat m m) (N : ℕ) :
    VectorOf (A:=A) (B:=A) N LinearMap.id (0 : SG.Vector N) := by
  have r : StationaryIso (LinearEquiv.refl ℤ (D A)) := fun _ => rfl
  let x := vector N r
  have u : VectorOf (A:=A) (B:=A) N LinearMap.id x := vector_spec N r
  have z : x = x + x := vector_unique u (vector_add u u)
  have e : x = 0 := add_left_cancel (z.symm.trans (add_zero x).symm)
  rwa [e] at u

theorem reverse_cost (s : StationaryIso g) (N : ℕ) :
    vector N (back s) = -vector N s := by
  have u := vector_add (vector_spec N (back s)) (vector_spec N s)
  have e : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id :=
    LinearMap.ext fun z => g.symm_apply_apply z
  rw [e] at u
  exact eq_neg_of_add_eq_zero_left (vector_unique u (cost_identity A N))

/-- Forward column action g from A to B. The first rectangle of a word
in that direction describes the inverse map. -/
def WordValue (N : ℕ) (g : D A ≃ₗ[ℤ] D B) (v : SG.Vector N) :=
  VectorOf (A:=A) (B:=B) N g.symm.toLinearMap v

theorem signed (s : StationaryIso g) (N : ℕ) : ∃! v, WordValue N g v :=
  (back s).single_vector N

theorem word_eq {v : SG.Vector N} (s : StationaryIso g) (w : WordValue N g v) :
    v = -vector N s :=
  (vector_unique w (vector_spec N (back s))).trans (reverse_cost s N)

end WilliamsSSE.Paper.Forward
end
