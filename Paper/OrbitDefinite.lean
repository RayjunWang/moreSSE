import Paper.OrbitLyapunov

/-! # A vanishing companion admits a positive definite solution -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}
open Filter Topology
variable {T U X Y : Sq k}
open scoped ComplexOrder

theorem dissipation (w : lyapunov T X = 1) (v : Col k) :
    pairing X v v - pairing X (T *ᵥ v) (T *ᵥ v) = star v ⬝ᵥ v := by
  rw [← pairing_mul,← pairing_sub,← lyapunov_eq,w,pairing,one_mulVec]

theorem Vanishes.lower (p : Vanishes T) (w : lyapunov T X = 1) (v : Col k) :
    0 ≤ pairing X v v := by
  apply le_of_tendsto (p.limit X v v)
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← mulVec_mulVec]
    apply le_trans _ ih
    rw [← sub_nonneg,dissipation w]
    exact dotProduct_star_self_nonneg _

theorem Vanishes.positive (p : Vanishes T) (w : lyapunov T X = 1) : X.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨p.hermitian w,?_⟩
  intro v h
  have j := dotProduct_star_self_pos_iff.mpr h
  rw [← dissipation w,sub_pos] at j
  exact (p.lower w _).trans_lt j

def Test (T : Sq k) := (∃! X, lyapunov T X = 1) ∧ ∃ X, lyapunov T X = 1 ∧ X.PosDef

theorem Vanishes.test (p : Vanishes T) : Test T := by
  obtain ⟨X,w,_⟩ := p.unique
  exact ⟨p.unique,X,w,p.positive w⟩

end WilliamsSSE.Paper.Orbit
end
