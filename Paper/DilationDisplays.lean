import Paper.DilationAll
import Paper.RenewalPrice

/-! # Changing coefficients without a surjectivity assumption -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation.Scalar
open Williams WilliamsSSE.Bridge Polynomial Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
open Williams.Layer Williams.PositiveDelay
open Renewal
variable {k c m N : ℕ} {f u v a g : Z}

variable {R S : Type} [CommRing R] [CommRing S] {I : Type} [Fintype I] [DecidableEq I]
  {l : I ↪ ℕ} {z : St R} {A : Matrix I I R}

theorem on_basis {z w : St S}
    (h : ∀ i, project z (single i 1) = project w (single i 1)) : project z = project w := by
  have a : (family S).Rep (w⁻¹*z) (fun v => project (w⁻¹*z) v) := rep_iff.mpr (fun _ => rfl)
  have b (i : ℕ) : project (w⁻¹*z) (single i 1) = single i 1 := by
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,h]
    exact Equiv.symm_apply_apply _ _
  have e : project (w⁻¹*z) = 1 := Equiv.Perm.ext (fun x => congrFun (a.basis b) x)
  rw [map_mul,map_inv,inv_mul_eq_one] at e
  exact e.symm

theorem display_map (φ : R →+* S) (h : Displays l z A)
    (t : Elementary.StableWord (φ.mapMatrix A)) : Displays l (push φ z) (φ.mapMatrix A) := by
  obtain ⟨w,p⟩ := t l
  apply p.of_project
  apply on_basis
  intro i
  have hm : single i (1:S) = φ ∘ single i 1 := by
    funext j
    by_cases e : i = j
    · subst j; simp [single_eq]
    simp [single_ne e]
  rw [hm,push_action]
  funext k
  by_cases e : k ∈ Set.range l
  · obtain ⟨j,rfl⟩ := e
    change φ ((project z (single i 1) ∘ l) j) = (project w _ ∘ l) j
    rw [h.named,p.named]
    simp [Matrix.mulVec,dotProduct,map_sum]
  have b : ∀ j, l j ≠ k := fun j v => e ⟨j,v⟩
  rw [Function.comp_apply,h.other k b,p.other k b]
  rfl

theorem commutes (c k : ℕ) (u : St Z) :
    push (reduce k) (push (substY c) u) = push (scale c k) (push (reduce k) u) := by
  rw [← MonoidHom.comp_apply,push_comp,← MonoidHom.comp_apply (push (scale c k)),push_comp]
  have e : (reduce k).comp (substY c) = (scale c k).comp (reduce k) :=
    RingHom.ext (fun x => (scale_reduce c k x).symm)
  rw [e]

end WilliamsSSE.Paper.Dilation.Scalar
end
