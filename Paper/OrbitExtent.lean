import Paper.OrbitPhaseBits

/-! # Heights of powers and of iterated columns -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}
open WilliamsSSE.Paper.Forms (Fits oneBit twoBit count)
variable {a b c K t d e : ℕ}

def powered (d a t : ℕ) := (d+a)*t
def rangeCost (d a b t : ℕ) := d+(powered d a t+b)

theorem power_size (h : ∀ i j, A i j ≤ 2^a) (n : ℕ) (i j : I) :
    (A^n) i j ≤ 2^powered (Fintype.card I) a n := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    simp [powered]
    split <;> decide
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    have z := sum_le_sum (s:=univ) (fun k _ => Nat.mul_le_mul (h i k) (ih k))
    rw [sum_const,card_univ,smul_eq_mul,← Nat.mul_assoc] at z
    have r : Fits (Fintype.card I * 2^a * 2^powered (Fintype.card I) a n)
        ((Fintype.card I+a)+powered (Fintype.card I) a n) :=
      ((count _).mul (show Fits (2^a) a from le_rfl)).mul (show Fits (2^_) _ from le_rfl)
    rw [show powered (Fintype.card I) a (n+1) =
      Fintype.card I+a+powered (Fintype.card I) a n by unfold powered; ring]
    exact z.trans r

theorem vector_size (h : ∀ i j, A i j ≤ 2^a) (u : ∀ i, (y i).natAbs ≤ 2^b) (t : ℕ) (i : I) :
    |iterateColumn A y t i| ≤ (2:ℝ)^rangeCost (Fintype.card I) a b t := by
  have g (j : I) : |(y j:ℝ)| ≤ 2^b := by
    have q : |y j| ≤ (2:ℤ)^b := by simpa using (Int.ofNat_le.mpr (u j))
    exact_mod_cast q
  have z (j : I) : |(realM (A^t)) i j * (y j:ℝ)| ≤ 2^powered (Fintype.card I) a t * 2^b := by
    rw [abs_mul]
    change |((A^t) i j:ℝ)| * _ ≤ _
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (A^t) i j)]
    exact mul_le_mul (by exact_mod_cast power_size h t i j) (g j) (abs_nonneg _) (by positivity)
  rw [iterateColumn,realM_pow,mulVec,dotProduct,rangeCost,pow_add,pow_add]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have r := sum_le_sum (s:=univ) (fun j _ => z j)
  rw [sum_const,card_univ,nsmul_eq_mul] at r
  exact r.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Fintype.card I).lt_two_pow_self.le) (by positivity))

theorem wide (h : t ≤ n) (g : ∀ i j, A i j ≤ 2^a) (i j : I) :
    (A^t) i j ≤ 2^powered (Fintype.card I) a n :=
  (power_size g _ _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))

theorem wide_col (h : t ≤ n) (g : ∀ i j, A i j ≤ 2^a) (u : ∀ i, (y i).natAbs ≤ 2^b) (i : I) :
    |iterateColumn A y t i| ≤ (2:ℝ)^rangeCost (Fintype.card I) a b n :=
  (vector_size g u t i).trans (pow_le_pow_right₀ (by norm_num)
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _))

end WilliamsSSE.Paper.Orbit
end
