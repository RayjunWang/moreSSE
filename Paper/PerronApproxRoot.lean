import Paper.PerronApproxBits

/-! # Starting the estimates at a normalized Perron eigenpair -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}

theorem approximation (p : Normal A r w x i) (u : ∀ i j, A i j ≤ m) (k : ℕ) :
    let D := radius (Fintype.card I) m
    Approx (line x) (2^k) D r (bisect A D k) 1 D := by
  let D := radius (Fintype.card I) m
  have s : r ≤ (D:ℝ) := radius_upper p u
  have f : 1 ≤ D := Nat.le_add_right 1 _
  have a : 0 < (2:ℝ)^k := by positivity
  have e : decode (bisect A D k) (2^k) 1 = ((bisect A D k:ℝ)/2^k : ℝ) := by
    simp [decode]
  have g : m ≤ D := by
    have l : Nonempty I := ⟨i⟩
    exact le_trans (Nat.le_mul_of_pos_left _ Fintype.card_pos) (Nat.le_add_left _ _)
  change Approx (line x) (2^k) D r (bisect A D k) 1 D
  refine ⟨by positivity,(line_eigen p.eigen u).up g,by simp,?_,?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans p.weight.rate)]
    exact s
  · rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact le_trans (div_le_iff₀ a |>.mpr (by rw [mul_comm];exact (enclose p s k).1)) s
  rw [e,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Nat.cast_pow,Nat.cast_ofNat]
  exact le_trans ((le_div_iff₀ a).mp (localize p s k)) (le_mul_of_one_le_right
    (Nat.cast_nonneg _) (by exact_mod_cast f))

end WilliamsSSE.Paper.PerronTest
end
