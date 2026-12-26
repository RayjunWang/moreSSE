import Paper.PerronCompare

/-! # Dyadic lower approximations computed using integer comparisons -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}

def bisect (A : Matrix I I ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let v := 2 * bisect A m k
    if above A (v+m) (2^(k+1)) then v else v+m

omit [DecidableEq I] in
theorem radius_upper (p : Normal A r w x i) (u : ∀ i j, A i j ≤ m) :
    r ≤ radius (Fintype.card I) m := by
  have g := (line_eigen p.eigen u).high (line_ne p)
  rw [Complex.norm_real,Real.norm_eq_abs] at g
  exact (le_abs_self _).trans g

theorem enclose (p : Normal A r w x i) (v : r ≤ m) (k : ℕ) :
    (bisect A m k : ℝ) ≤ 2^k*r ∧ 2^k*r ≤ (bisect A m k : ℝ)+m := by
  induction k with
  | zero =>
    simp only [bisect,Nat.cast_zero,pow_zero,one_mul,zero_add]
    exact ⟨le_trans zero_le_one p.weight.rate,v⟩
  | succ k ih =>
    rw [bisect]
    split
    · rename_i f
      rw [above_iff p] at f
      push_cast at f ⊢
      exact ⟨by rw [pow_succ']; linarith [ih.1],f.le⟩
    · rename_i f
      rw [above_iff p, not_lt] at f
      push_cast at f ⊢
      exact ⟨f,by rw [pow_succ']; linarith [ih.2]⟩

theorem bisect_bound (p : Normal A r w x i) (v : r ≤ m) (k : ℕ) :
    bisect A m k ≤ 2^k*m := by
  have s := (enclose p v k).1.trans (mul_le_mul_of_nonneg_left v (by positivity))
  exact_mod_cast s

theorem localize (p : Normal A r w x i) (v : r ≤ m) (k : ℕ) :
    |(bisect A m k:ℝ)/2^k - r| ≤ (m:ℝ)/2^k := by
  obtain ⟨s,t⟩ := enclose p v k
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) m)]

end WilliamsSSE.Paper.PerronTest
end
