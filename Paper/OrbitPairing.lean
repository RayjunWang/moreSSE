import Paper.OrbitVanish
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # A sesquilinear pairing for testing the discrete Lyapunov equation -/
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

def pairing (X : Sq k) (v u : Col k) := star v ⬝ᵥ X *ᵥ u

theorem pairing_mul (T X : Sq k) (v u : Col k) :
    pairing (Tᴴ*X*T) v u = pairing X (T *ᵥ v) (T *ᵥ u) := by
  rw [pairing,pairing,star_mulVec,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]

theorem pairing_sub (X Y : Sq k) (v u : Col k) :
    pairing (X-Y) v u = pairing X v u - pairing Y v u := by
  rw [pairing,sub_mulVec,dotProduct_sub,pairing,pairing]

theorem pairing_single (X : Sq k) (i j : Fin k) :
    pairing X (Pi.single i 1) (Pi.single j 1) = X i j := by
  have t : star (Pi.single i 1 : Col k) = (Pi.single i 1 : Col k) := by
    funext j
    by_cases b : i = j
    · subst i
      simp
    · simp [Pi.single_eq_of_ne (Ne.symm b)]
  rw [pairing,t,single_dotProduct,one_mul]
  simp [mulVec,dotProduct,Pi.single_apply]

theorem pairing_continuous (X : Sq k) :
    Continuous (fun p : Col k × Col k => pairing X p.1 p.2) := by
  simp only [pairing,mulVec,dotProduct,Pi.star_apply]
  fun_prop

theorem Vanishes.limit (p : Vanishes T) (X : Sq k) (v u : Col k) :
    Tendsto (fun m : ℕ => pairing X (T^m *ᵥ v) (T^m *ᵥ u)) atTop (𝓝 0) := by
  have j := (pairing_continuous X).continuousAt.tendsto.comp ((p v).prodMk_nhds (p u))
  have z : pairing X 0 0 = 0 := by simp [pairing]
  rw [← z]
  exact j

end WilliamsSSE.Paper.Orbit
end
