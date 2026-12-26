import Paper.FactorBits

/-! # The truncated product formula in symbol coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Layer Symbols
open Williams.Congruence Matrix
variable {N : ℕ}

theorem product_fold (s : List ℕ) :
    1 - fold s * X = (s.map fun i => (1-X^(i+1) : Z)).prod := by
  induction s with
  | nil => simp [fold]
  | cons i s ih =>
    rw [List.map_cons,List.prod_cons,← ih,fold,pow_succ]
    unfold plus
    ring

theorem fold_groups (s : List (List ℕ)) :
    1 - fold s.flatten * X = (s.map fun l => (1 - fold l * X : Z)).prod := by
  induction s with
  | nil => simp [fold]
  | cons i s ih =>
    rw [List.flatten_cons,List.map_cons,List.prod_cons,← ih,product_fold,product_fold,
      product_fold,List.map_append,List.prod_append]

theorem polynomial_code (a : SG.Vector N) :
    1-code a*X = ∏ i : Fin N, (1-X^(i.val+1))^((-a) i).val := by
  rw [code,digits,fold_groups,List.map_ofFn,Fin.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply,product_fold,List.map_replicate,List.prod_replicate]

theorem euler (a : SG.Vector N) :
    f a = clip N (∏ i : Fin N, (1-X^(i.val+1))^((-a) i).val) := by
  rw [← polynomial_code,f,x]
  ext i
  rw [clip_coeff,coeff_sub,coeff_sub]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_mul_X,coeff_mul_X,clip_coeff,coeff_one,if_neg (Nat.succ_ne_zero i)]
    by_cases b : i+1 ≤ N
    · rw [if_pos b,if_pos (show i ≤ N-1 by omega)]
    rw [if_neg b]
    by_cases p : 0 < N
    · rw [if_neg (show ¬i ≤ N-1 by omega),sub_zero]
    have n : N=0 := by omega
    subst N
    simp [code,digits,fold]

end WilliamsSSE.Paper.Factorial
end
