import Paper.OrbitRatio

/-! # An explicit coefficient bound on a polynomial evaluated on an eigenline -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Polynomial
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {x : I → ℂ} {z : ℂ} {m h d : ℕ}

/-- The degree bound need not be attained. This includes the zero polynomial. -/
def Coefficients (f : ℤ[X]) (d h : ℕ) :=
  f.natDegree ≤ d ∧ ∀ i ≤ d, (f.coeff i).natAbs ≤ h

theorem Coefficients.tail {f : ℤ[X]} (b : Coefficients f (d+1) h) :
    Coefficients f.divX d h := by
  obtain ⟨a,c⟩ := b
  refine ⟨by rw [natDegree_divX_eq_natDegree_tsub_one]; omega,fun i hi => ?_⟩
  rw [coeff_divX]
  exact c _ (Nat.succ_le_succ hi)

theorem eigen_bounds {M : Matrix I I ℤ} (p : Height M m) (s : x ≠ 0)
    (a : liftInt M *ᵥ x = z • x) (w : z ≠ 0) :
    1 ≤ ((1+(Fintype.card I:ℝ)*m)^Fintype.card I)*‖z‖ ∧
    ‖z‖ ≤ (Fintype.card I:ℝ)*m := by
  refine ⟨?_,spectral_upper s a p.complex⟩
  simpa only [reciprocal,radius,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul] using lower p s a w

theorem Rep.polynomial (a : Rep x z m) (f : ℤ[X]) (b : Coefficients f d h) :
    Rep x (aeval z f) (h * radius (Fintype.card I) m ^ d) := by
  have c (t : ℤ) : aeval z (C t) = (t : ℂ) := by simp
  induction d generalizing f with
  | zero =>
    have e := eq_C_of_natDegree_le_zero b.1
    rw [pow_zero,mul_one,e,c]
    exact Rep.integer x _ (b.2 0 le_rfl)
  | succ d ih =>
    have e := congrArg (aeval z) (divX_mul_X_add f)
    rw [map_add,map_mul,aeval_X,c] at e
    rw [← e]
    refine (((ih f.divX b.tail).mul a).add (Rep.integer x _ (b.2 0 (Nat.zero_le _)))).up ?_
    have r : 1 ≤ radius (Fintype.card I) m ^ d :=
      Nat.succ_le_of_lt (by unfold radius; positivity)
    have w := Nat.mul_le_mul_left h r
    rw [pow_succ]
    unfold radius at *
    nlinarith

end WilliamsSSE.Paper.Orbit
end
