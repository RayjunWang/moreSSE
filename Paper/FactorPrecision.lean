import Paper.FactorClear
import Paper.ComparisonPad
import Paper.SaturationCompare

/-! # The correction preserves the lower Steinberg class -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.Congruence Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I Z}
  {s : Finset (I × I)} {i j : I}

open Williams.StationaryTriangles Filter
open WilliamsSSE.Delay WilliamsSSE.Detection
variable {e : I ↪ ℕ} {v₀ : St (RingAt k)} {M : Type} [AddCommGroup M] [Module Z M]
  {P Q : Matrix I I Z} {g y : I → M}

theorem reduce_twice (h : n ≤ k) (z : St Z) :
    push (downgrade h) (push (reduce k) z) = push (reduce n) z := by
  rw [← MonoidHom.comp_apply,push_comp]
  exact congrArg (fun φ : Z →+* RingAt n => push φ z) (RingHom.ext (downgrade_reduce h))

theorem raise_lift (hk : 0 < k) (u : Saturation.Lift e v₀ A)
    (r : Relative (aug hk) v₀) (l : (reduce (k+k)).mapMatrix A = 1) :
    ∃ v : St (RingAt (k+k)), Saturation.Lift e v A ∧ Relative (aug (by omega : 0<k+k)) v ∧
      ∀ {n} (h : n ≤ k), push (downgrade (show n ≤ k+k by omega)) v =
        push (downgrade h) v₀ := by
  obtain ⟨w,t,z⟩ := u.word
  refine ⟨_,⟨u.det,u.stable,w,t,rfl⟩,⟨?_,?_⟩,?_⟩
  · have b := t.changed (reduce (k+k)) (Layer.onto _)
    rw [l] at b
    exact (b.project_eq (Displays.one e)).trans (map_one _)
  · rw [← aug_downgrade (by omega : k≤k+k) hk,← push_comp,MonoidHom.comp_apply,
      reduce_twice,z,r.2]
  intro n h
  rw [← z,reduce_twice,reduce_twice]

theorem high_lift (hk : 0 < k) (u : Saturation.Lift e v₀ A)
    (r : Relative (aug hk) v₀) (l : Clean k ∅ A) :
    ∃ B, Depth.Word ((X:Z)^k) B ∧ ∃ v : St (RingAt (k+k)), Saturation.Lift e v (B*A) ∧
      Relative (aug (by omega : 0<k+k)) v ∧ ∀ {n} (h : n ≤ k),
        push (downgrade (show n ≤ k+k by omega)) v = push (downgrade h) v₀ := by
  obtain ⟨B,z,b⟩ := l.correct
  have g := (Saturation.Lift.deep e z).mul u
  rw [one_mul] at g
  exact ⟨B,z,raise_lift hk g r b⟩

end WilliamsSSE.Paper.Factorial
end
