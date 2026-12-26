import Paper.OrbitCriterion

/-! # Heights for a polynomial number of steps of an integer linear orbit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
variable [DecidableEq I] {f : ℕ → ℝ} {h b' N : ℕ}

def stepSize (e d m : ℕ) := d*(e*m)

omit [DecidableEq I] in
theorem multiply_vector (p : Height M m) (q : ∀ i, Rep u (y i) n) (i : I) :
    Rep u ((liftInt M *ᵥ y) i) (stepSize (Fintype.card J) (Fintype.card I) m * n) := by
  unfold stepSize
  rw [Nat.mul_assoc]
  exact Rep.sum (fun j => (Rep.integer u (M i j) (p i j)).mul (q j))

theorem power_vector (p : Height M m) (q : ∀ i, Rep u (y i) n) (k : ℕ) (i : I) :
    Rep u (((liftInt M)^k *ᵥ y) i)
      ((stepSize (Fintype.card J) (Fintype.card I) m)^k * n) := by
  induction k generalizing i with
  | zero => rw [pow_zero,one_mulVec,pow_zero,one_mul]; exact q _
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,pow_succ',Nat.mul_assoc]
    exact multiply_vector p ih i

def vectorCost (e d m n : ℕ) := (1+stepSize e d m)^(2*d)*n

theorem short_power (p : Height M m) (q : ∀ i, Rep u (y i) n)
    (t : k ≤ 2*Fintype.card I) (i : I) :
    Rep u (((liftInt M)^k *ᵥ y) i) (vectorCost (Fintype.card J) (Fintype.card I) m n) := by
  apply (power_vector p q k i).up
  unfold vectorCost
  apply Nat.mul_le_mul_right
  exact (Nat.pow_le_pow_left (Nat.le_add_left _ 1) k).trans (Nat.pow_le_pow_right (by omega) t)

omit [DecidableEq I] in
theorem measure (p : ∀ i, Rep u (z*x i) h) (q : ∀ i, Rep u (y i) n) :
    Rep u (z * (x ⬝ᵥ y)) (Fintype.card I * (Fintype.card J * h * n)) := by
  rw [dotProduct,mul_sum]
  apply Rep.sum
  intro i
  rw [← mul_assoc]
  exact (p i).mul (q i)

end WilliamsSSE.Paper.Orbit
end
