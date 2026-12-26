import Paper.ResidueTest

/-! # The binomial coefficients of repeated addition -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

theorem copies_unit (x y : R) (m : ℕ) : 1-y*copies x y m = (1-y*x)^m := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [copies,plus_mul,ih,pow_succ]

theorem move_copies {S : Type} [CommRing S] (f : R →+* S) (x y : R) (m : ℕ) :
    f (copies x y m) = copies (f x) (f y) m := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [copies,copies,plus,plus,map_add,map_mul,map_sub,map_mul,map_one,ih]

def item (x : R) (r m j : ℕ) := ((-1:R)^j * (m.choose (j+1):R)) * x^(r*(j+1)-1)

theorem items {x : R} (u : 0 < r) (m : ℕ) :
    1-x * (∑ j ∈ range m, item x r m j) = (1-x^r)^m := by
  rw [show (1:R)-x^r = -x^r+1 by ring,add_pow,sum_range_succ',sub_eq_add_neg]
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one]
  rw [add_comm _ (1:R),Finset.mul_sum,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have a : 1 ≤ r*(j+1) := Nat.mul_pos u (Nat.succ_pos _)
  rw [item,neg_eq_neg_one_mul (x^r),mul_pow,← pow_mul,pow_succ (-1:R) j]
  rw [mul_left_comm x,← pow_succ',Nat.sub_add_cancel a]
  ring

open Polynomial in
theorem polynomial (u : 0 < r) (m : ℕ) :
    copies (X^(r-1)) X m = ∑ j ∈ range m, item (X:Polynomial ℤ) r m j := by
  apply mul_left_cancel₀ X_ne_zero
  have e := copies_unit ((X:Polynomial ℤ)^(r-1)) X m
  rw [← pow_succ',Nat.sub_add_cancel u] at e
  exact sub_right_inj.mp (e.trans (items u m).symm)

theorem expansion (u : 0 < r) (m : ℕ) :
    copies (tau N^(r-1)) (tau N) m = ∑ j ∈ range m, item (tau N) r m j := by
  have a := congrArg (reduce N) (polynomial u m)
  simpa only [move_copies,map_pow,map_sum,item,map_mul,map_neg,map_one,map_natCast,tau] using a

end WilliamsSSE.Paper.Residues
end
