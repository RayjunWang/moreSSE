import Paper.StationaryCoker

/-!
# The stationary direct limit is the polynomial cokernel, including time
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix Polynomial
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Bridge
variable {m n k a : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n}

theorem onto_bijective (A : Mat m m) : Function.Bijective (ontoPresentation A) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨i,v,rfl⟩ := represent z
    intro h
    rw [onto_level] at h
    have e : evInt (initial A) v = 0 := (columnModel A).cancel i (h.trans (smul_zero _).symm)
    obtain ⟨j,p⟩ := (columnModel A).dies.mp e
    rw [← raise_by i j,ints_pow,p,map_zero]
  intro z
  obtain ⟨i,h⟩ := (columnModel A).eventually z
  obtain ⟨v,e⟩ := h i le_rfl
  exact ⟨atLevel A i v,(onto_level A i v).trans e⟩

def presentationEquiv (A : Mat m m) : D A ≃ₗ[ℤ] Presentation A :=
  LinearEquiv.ofBijective (ontoPresentation A) (onto_bijective A)

theorem presentation_at (i : ℕ) (x : Column m) :
    presentationEquiv A (atLevel A i x) = (X : ℤ[X])^i • evInt (initial A) x :=
  onto_level A i x

theorem presentation_time (x : D A) :
    presentationEquiv A (time A x) = (X : ℤ[X]) • presentationEquiv A x := by
  obtain ⟨i,u,rfl⟩ := represent x
  rw [time_at,presentation_at,presentation_at,pow_succ',mul_smul]

theorem presentation_action {f : D B →ₗ[ℤ] D A} (h : Models f U a) (i : ℕ) (x : Column n) :
    presentationEquiv A (f (atLevel B i x)) =
      (X : ℤ[X])^(i+a) • evInt (initial A) (ints U *ᵥ x) := by
  rw [h,presentation_at]

end WilliamsSSE.Paper.Stationary
end
