import Paper.OrbitPower

/-! # A uniform common denominator for every observation used by the test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
variable [DecidableEq I] {f : ℕ → ℝ} {h b' N : ℕ}

def lambdaCost (e d m : ℕ) := (1+e*m)^(2*d)
def dataCost (e d m n h : ℕ) :=
  1 + e*lambdaCost e d m*h + e*lambdaCost e d m*(d*(e*h*vectorCost e d m n))

theorem lambda_power (p : Rep u a m) (t : k ≤ 2*d) :
    Rep u (a^k) (lambdaCost (Fintype.card J) d m) := by
  apply (p.pow k).up
  exact (Nat.pow_le_pow_left (Nat.le_add_left _ 1) k).trans (Nat.pow_le_pow_right (by omega) t)

theorem clear (w : a ≠ 0) (t : k ≤ n) :
    a^n*z*observed a V x y k = a^(n-k)*(z*(x ⬝ᵥ (V^k *ᵥ y))) := by
  have e : a^n * (a⁻¹)^k = a^(n-k) := by
    rw [← pow_sub_mul_pow a t,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ w),mul_one]
  rw [observed,← e]
  ring

theorem record (p : Height M m) (q : ∀ i, Rep u (y i) n)
    (s : ∀ i, Rep u (z*x i) h) (r : Rep u z h) (b : z ≠ 0)
    (j : Rep u a m) (t : a ≠ 0) (w : u ≠ 0) (e : complexify f = observed a (liftInt M) x y) :
    Recorded f (Fintype.card I) u (a^(2*Fintype.card I)*z)
      (dataCost (Fintype.card J) (Fintype.card I) m n h) := by
  let d := Fintype.card I
  refine ⟨w,mul_ne_zero (pow_ne_zero _ t) b,by unfold dataCost;omega,?_,?_⟩
  · exact ((lambda_power j (le_refl (2*d))).mul r).up (by unfold dataCost d;omega)
  intro i hi
  rw [e,clear t hi]
  have a' := lambda_power j (Nat.sub_le (2*d) i)
  exact (a'.mul (measure s (short_power p q hi))).up (by unfold dataCost d;omega)

end WilliamsSSE.Paper.Orbit
end
