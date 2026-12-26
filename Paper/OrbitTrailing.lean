import Paper.OrbitRoots

/-! # The first nonzero coefficient is a product of nonzero eigenvalues, up to sign -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
open Polynomial
variable {l : List ℂ} {B : ℝ}

theorem trailing (h : z ≠ 0) : (X - C z).trailingCoeff = -z := by
  rw [trailingCoeff_eq_coeff_zero]
  · simp
  simp [h]

theorem trailing_bound (p : 1 ≤ B) (q : ‖z‖ ≤ B) : ‖(X - C z).trailingCoeff‖ ≤ B := by
  by_cases h : z = 0
  · simpa [h,trailingCoeff,natTrailingDegree_X] using p
  rw [trailing h,norm_neg]
  exact q

theorem initial_bound (p : 1 ≤ B) (q : ∀ z ∈ l, ‖z‖ ≤ B) :
    ‖(factors l).trailingCoeff‖ ≤ B^l.length := by
  induction l with
  | nil => simp [factors,trailingCoeff]
  | cons z l ih =>
    rw [show factors (z::l)=(X-C z)*factors l by simp [factors],
      trailingCoeff_mul,norm_mul,List.length_cons,pow_succ']
    exact mul_le_mul (trailing_bound p (q _ List.mem_cons_self))
      (ih (fun t h => q t (List.mem_cons_of_mem _ h))) (norm_nonneg _) (zero_le_one.trans p)

theorem separate_root (p : 1 ≤ B) (q : ∀ z ∈ l, ‖z‖ ≤ B)
    (e : 1 ≤ ‖(factors l).trailingCoeff‖) (t : z ∈ l) (h : z ≠ 0) :
    1 ≤ B^l.length * ‖z‖ := by
  classical
  have u := List.perm_cons_erase t
  have b : factors l = (X-C z)*factors (l.erase z) := by
    rw [factors,(u.map _).prod_eq,List.map_cons,List.prod_cons,factors]
  rw [b,trailingCoeff_mul,trailing h,norm_mul,norm_neg,mul_comm] at e
  have g := initial_bound (l:=l.erase z) p (fun a h => q a (List.mem_of_mem_erase h))
  exact e.trans (mul_le_mul_of_nonneg_right (g.trans
    (pow_le_pow_right₀ p (by have := u.length_eq; simp only [List.length_cons] at this; omega)))
    (norm_nonneg _))

end WilliamsSSE.Paper.Orbit
end
