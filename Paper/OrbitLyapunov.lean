import Paper.OrbitPairing

/-! # Existence and uniqueness of the Lyapunov solution by finite-dimensionality -/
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

def lyapunov (T : Sq k) : Sq k →ₗ[ℂ] Sq k where
  toFun X := X - Tᴴ*X*T
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' a X := by
    simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem lyapunov_eq (T X : Sq k) : lyapunov T X = X - Tᴴ*X*T := rfl

theorem Vanishes.kernel (p : Vanishes T) (q : lyapunov T X = 0) : X = 0 := by
  rw [lyapunov_eq,sub_eq_zero] at q
  have h (v u : Col k) (m : ℕ) : pairing X (T^m *ᵥ v) (T^m *ᵥ u) = pairing X v u := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',← mulVec_mulVec,← mulVec_mulVec,← pairing_mul,← q,ih]
  ext i j
  rw [Matrix.zero_apply,← pairing_single X i j]
  have w := p.limit X (Pi.single i 1) (Pi.single j 1)
  simp_rw [h] at w
  exact tendsto_nhds_unique tendsto_const_nhds w

theorem Vanishes.injective (p : Vanishes T) : Function.Injective (lyapunov T) := by
  intro X Y e
  exact sub_eq_zero.mp (p.kernel (by rw [map_sub,e,sub_self]))

theorem Vanishes.unique (p : Vanishes T) : ∃! X, lyapunov T X = 1 := by
  obtain ⟨X,q⟩ := LinearMap.surjective_of_injective p.injective (1 : Sq k)
  exact ⟨X,q,fun _ j => p.injective (j.trans q.symm)⟩

theorem Vanishes.hermitian (p : Vanishes T) (w : lyapunov T X = 1) : X.IsHermitian := by
  apply p.injective
  rw [w,lyapunov_eq]
  rw [lyapunov_eq] at w
  have g := congrArg Matrix.conjTranspose w
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_one,← Matrix.mul_assoc] at g
  exact g

end WilliamsSSE.Paper.Orbit
end
