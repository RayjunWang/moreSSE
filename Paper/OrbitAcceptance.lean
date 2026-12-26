import Paper.OrbitStrict
import Paper.OrbitExtent

/-! # Necessity of one of the two finite tests -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}
open WilliamsSSE.Paper.Forms (Fits oneBit twoBit count)
variable {a b c K t d e : ℕ}

def EventuallyNonnegative (v : ℕ → J → ℝ) := ∃ n, ∀ i ≥ n, 0 ≤ v i

def Accept (A : Matrix I I ℕ) (y : I → ℤ) (ι : J → I) (w : J → ℝ) (r : ℝ) :=
  ZeroWindow (phaseAt A y ι) (Fintype.card I) ∨ inspect (scalarSeq A y ι w r) (Fintype.card I)

omit [DecidableEq J] in
theorem necessary (p : Normal P r w x j)
    (u : inspect (scalarSeq A y ι w r) (Fintype.card I) ↔
      ∃ i ≥ N, 0 < scalarSeq A y ι w r i)
    (e : EventuallyNonnegative (phaseAt A y ι)) : Accept A y ι w r := by
  by_cases h : inspect (scalarSeq A y ι w r) (Fintype.card I)
  · exact .inr h
  left
  apply (zeros A y ι).1.mp
  obtain ⟨n,q⟩ := e
  refine ⟨N+n,?_⟩
  intro i t
  by_contra b
  apply h
  have s := strict_mean p.weight (q i (by omega)) b
  have z : 0 < r := zero_lt_one.trans_le p.weight.rate
  exact u.mpr ⟨i,by omega,mul_pos (pow_pos (inv_pos.mpr z) _) s⟩

def exponent (d a b c U : ℕ) := 2+c+rangeCost d a b U

theorem tolerance (q : 2 ≤ k) (w : Fits k c) (d a b U : ℕ) :
    ((2:ℝ)^exponent d a b c U)⁻¹ ≤ Orbit.margin k := by
  have r : 0 < k := by omega
  rw [Orbit.margin,one_div,inv_le_inv₀ (by positivity) (by positivity)]
  have y : (4:ℕ) * k ≤ 2^exponent d a b c U := by
    exact le_trans ((show Fits 4 2 from le_rfl).mul w)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  exact_mod_cast y

omit [Fintype J] [DecidableEq J] in
theorem col_bound (hA : ∀ i j, A i j ≤ 2^a) (hy : ∀ i, (y i).natAbs ≤ 2^b)
    (w : t ≤ n) (ι : J → I) (i : J) (c : ℕ) :
    |phaseAt A y ι t i| ≤ (2:ℝ)^exponent (Fintype.card I) a b c n :=
  (wide_col w hA hy _).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))

end WilliamsSSE.Paper.Orbit
end
