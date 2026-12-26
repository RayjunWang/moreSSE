import Paper.RenewalPositive

/-! # The return relation supplies a strict polynomial order bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}

def surplus (h k : ℕ) : Z :=
  C 2 * (X^h * window h k) + X^k + X^(k+2) - C 3 * X^(h+k) - C 2 * X^(k+1)

theorem Width.nonneg (q : Width h k) (i : ℕ) : 0 ≤ (window h k).coeff i := by
  by_cases t : h ≤ i ∧ i < h+k
  · exact (by decide : (0:ℤ) ≤ 2).trans (lower t.1 t.2)
  rw [q.zero (by omega)]

theorem Width.surplus_nonneg (q : Width h k) (i : ℕ) : 0 ≤ (surplus h k).coeff i := by
  have := q.min
  have := q.length
  simp only [surplus,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow]
  have v := q.nonneg (i-h)
  by_cases e : i=h+k ∨ i=k+1
  · have t := lower (h:=h) (k:=k) (i:=i-h) (by omega) (by omega)
    split_ifs <;> omega
  rw [if_neg (show i ≠ h+k by omega),if_neg (show i ≠ k+1 by omega)]
  split_ifs <;> omega

theorem surplus_eq (h k : ℕ) :
    surplus h k = window h k * (1-X) - X^h - 2*X^h*(1-window h k) := by
  have e : run k * (X-1) = X^k-1 := geom_sum_mul X k
  have v : window h k = 3 * (X^h * run k) + X^k - X^(k+1) := by
    rw [window,show (C 3 : Z) = 3 by norm_num]; rfl
  rw [surplus,v,show (C 2 : Z) = 2 by norm_num,show (C 3 : Z) = 3 by norm_num,
    pow_add _ h k,pow_succ,pow_add _ k 2]
  linear_combination 3*X^h*e

theorem Width.strict (q : Width h k) (e : f = 1-window h k)
    {S : Subsemiring (Space f)} (x : red f X ∈ S) :
    1-red f X-red f X^h ∈ S := by
  have z : red f (1-window h k) = 0 := by rw [← e,vanishes]
  rw [map_sub,map_one,sub_eq_zero] at z
  have t := from_coeff x _ q.surplus_nonneg
  rw [surplus_eq] at t
  simpa only [map_sub,map_mul,map_pow,map_one,← z,sub_self,mul_zero,sub_zero,one_mul] using t

theorem Width.positive_pair (q : Width h k) (e : f = 1-window h k)
    {S : Subsemiring (Space f)} (x : red f X ∈ S)
    (hd : 0 < d) {c : Z} (t : f-X = unitPoly d * c) :
    red f (unitPoly d) ∈ S ∧ red f (partner d c) ∈ S ∧
    red f (unitPoly d) * red f (partner d c) = 1 := by
  have a : red f (unitPoly d) ∈ S := by
    rw [unitPoly,map_add,map_one,map_pow]
    exact S.add_mem S.one_mem (S.pow_mem x d)
  have b : red f (unitPoly d) * red f (partner d c) = 1 := by
    rw [← map_mul,pair hd t,map_add,map_mul,vanishes,mul_zero,add_zero,map_one]
  exact ⟨a,invert_positive x (q.strict e x) hd b,b⟩

end WilliamsSSE.Paper.Renewal
end
