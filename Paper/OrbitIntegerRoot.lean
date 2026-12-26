import Paper.OrbitTrailing

/-! # An explicit reciprocal bound over the integers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
open Polynomial

def liftInt (M : Matrix I I ℤ) := M.map (Int.castRingHom ℂ)
def Height (M : Matrix I I ℤ) (m : ℕ) := ∀ i j, (M i j).natAbs ≤ m

omit [Fintype I] in
theorem Height.complex (p : Height M m) (i j : I) : ‖liftInt M i j‖ ≤ m := by
  change ‖(M i j:ℂ)‖ ≤ _
  rw [Complex.norm_intCast]
  exact_mod_cast (show |M i j| ≤ (m:ℤ) by simpa using (Int.ofNat_le.mpr (p i j)))

theorem integer_lower {P : ℤ[X]} (h : P.map (Int.castRingHom ℂ) ≠ 0) :
    1 ≤ ‖(P.map (Int.castRingHom ℂ)).trailingCoeff‖ := by
  have t := mt trailingCoeff_eq_zero.mp h
  rw [trailingCoeff,coeff_map,Int.coe_castRingHom] at t ⊢
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (by intro e; rw [e] at t;exact t (by simp) : P.coeff
    (P.map (Int.castRingHom ℂ)).natTrailingDegree ≠ 0)

def radius (d m : ℕ) := 1+d*m
def reciprocal (d m : ℕ) := (radius d m)^d

theorem lower (p : Height M m) (t : x ≠ 0) (q : liftInt M *ᵥ x = z • x)
    (h : z ≠ 0) : 1 ≤ reciprocal (Fintype.card I) m * ‖z‖ := by
  classical
  have u : 1 ≤ ‖(liftInt M).charpoly.trailingCoeff‖ := by
    have nz := (liftInt M).charpoly_monic.ne_zero
    rw [liftInt,charpoly_map] at nz ⊢
    exact integer_lower nz
  have g : 1 ≤ (radius (Fintype.card I) m:ℝ) := by simp [radius];positivity
  have j (a : ℂ) (w : a ∈ eigenlist (liftInt M)) : ‖a‖ ≤ radius (Fintype.card I) m := by
    obtain ⟨y,e,f⟩ := root_iff.mp w
    rw [radius,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    exact (spectral_upper e f p.complex).trans (le_add_of_nonneg_left zero_le_one)
  rw [← factorization] at u
  have v := separate_root g j u (root_iff.mpr ⟨x,t,q⟩) h
  rw [degree] at v
  rw [reciprocal,Nat.cast_pow]
  exact v

end WilliamsSSE.Paper.Orbit
end
