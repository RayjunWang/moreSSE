import Paper.LocalityPath
import Paper.ObstructionLaws

/-! # Identifying the marked presentation with the stationary direct limit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.PositiveDelay Williams.StationaryTriangles Williams.Components
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Bridge Matrix Polynomial Filter
open WilliamsSSE.Signed (Mat)
open Orbits Periods Transport Layers
variable {M : Type} [AddCommGroup M] [Module Z M]
  {m d n N k K : ℕ} {E : Mat m m} {J : Mat d d}
  {P Q : Matrix (Fin n) (Fin n) Z} {a b : Fin n → M} {e : Fin n ↪ ℕ}
  {a₀ : Fin m → M} {b₀ : Fin d → M} {π : Plan.Match N J E}
open Stationary
variable (p : Model (Bridge.turn (ints E)) a₀) (q : Model (Bridge.turn (ints J)) b₀)

/-- The map respects both the labelling of vertices and the time convention. -/
def evaluationMap (p : Model (Bridge.turn (ints E)) a₀) : D E →ₗ[ℤ] M :=
  Module.DirectLimit.lift ℤ ℕ _ (bond E)
    (fun i => (X : Z)^i • evInt a₀) (by
      intro i j hij x
      simp only [bond,LinearMap.smul_apply,toLin'_apply,ints_pow]
      conv_lhs => lhs; rhs; rw [← Nat.add_sub_of_le hij]
      rw [pow_add,mul_smul,p.travel])

theorem eval_at (i : ℕ) (x : Column m) :
    evaluationMap p (atLevel E i x) = (X : Z)^i • evInt a₀ x :=
  Module.DirectLimit.lift_of _ _ _

theorem eval_bijective : Function.Bijective (evaluationMap p) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    obtain ⟨i,v,rfl⟩ := represent x
    rw [eval_at] at h
    have f := p.cancel i
    have a : evInt a₀ v = 0 := f (h.trans (smul_zero _).symm)
    obtain ⟨s,g⟩ := p.dies.mp a
    rw [← raise_by i s,ints_pow,g,map_zero]
  intro x
  obtain ⟨i,h⟩ := p.eventually x
  obtain ⟨v,hv⟩ := h i le_rfl
  exact ⟨atLevel E i v,(eval_at p i v).trans hv⟩

def realization : D E ≃ₗ[ℤ] M := LinearEquiv.ofBijective _ (eval_bijective p)

theorem realize_at (i : ℕ) (v : Column m) :
    realization p (atLevel E i v) = (X:Z)^i • evInt a₀ v := eval_at p i v

theorem realize_time (z : D E) : realization p (time E z) = (X:Z) • realization p z := by
  obtain ⟨i,x,rfl⟩ := represent z
  rw [time_at,realize_at,realize_at,pow_succ',mul_smul]

def identification : D J ≃ₗ[ℤ] D E := (realization q).trans (realization p).symm

theorem through (z : D J) : realization p (identification p q z) = realization q z :=
  (realization p).apply_symm_apply _

theorem stationary : StationaryIso (identification p q) := by
  intro z
  apply (realization p).injective
  rw [through,realize_time,realize_time,through]

end WilliamsSSE.Paper.Locality
end
