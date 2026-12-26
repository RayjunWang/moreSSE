import Paper.LyapArray

/-! # Uniqueness and an integral formula for a scaled solution -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}
variable {R : Type} [CommRing R] {δ : ℂ} {T U X Y : Sq k}
open scoped ComplexOrder

theorem unique_sol (a : δ ≠ 0) (f : U = δ • T) (c : Tᵀ = Tᴴ) :
    (∃! X, lyapunov T X = 1) ↔ (linear δ U).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det]
  constructor
  · rintro ⟨X,e,g⟩
    have w := (linear_equation a f c).mpr e
    apply mulVec_injective_iff_isUnit.mp
    intro v u j
    have eq := g (unpack (v-u+pack X)) ((linear_equation a f c).mp (by
      rw [pack_unpack,mulVec_add,mulVec_sub,j,sub_self,zero_add,w]))
    have t := congrArg pack eq
    rw [pack_unpack,add_eq_right,sub_eq_zero] at t
    exact t
  intro d
  obtain ⟨v,b⟩ := (mulVec_surjective_iff_isUnit.mpr d) (rhs δ k)
  refine ⟨unpack v,(linear_equation a f c).mp (by rw [pack_unpack,b]),?_⟩
  intro Y y
  apply pack_injective
  rw [pack_unpack]
  exact (mulVec_injective_iff_isUnit.mpr d) (((linear_equation a f c).mpr y).trans b.symm)

theorem unique_hermitian (g : ∃! Y, lyapunov T Y = 1) (p : lyapunov T X = 1) :
    X.IsHermitian := by
  refine g.unique ?_ p
  rw [lyapunov_eq]
  rw [lyapunov_eq] at p
  have w := congrArg Matrix.conjTranspose p
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_one,← Matrix.mul_assoc] at w
  exact w

def solution (v : R) (P : Square k R) : Square k R :=
  (linear v P).det • unpack ((linear v P).cramer (rhs v k))

theorem formula (a : δ ≠ 0) (f : U = δ • T) (c : Tᵀ = Tᴴ) (b : lyapunov T X = 1) :
    solution δ U = (linear δ U).det^2 • X := by
  rw [solution,← (linear_equation a f c).mpr b,cramer_eq_adjugate_mulVec,mulVec_mulVec,
    adjugate_mul,smul_mulVec,one_mulVec,sq,← smul_smul]
  rfl

end WilliamsSSE.Paper.PerronTest
end
