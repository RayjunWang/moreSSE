import Paper.DeleteGrowth

/-! # Rectangular products over arbitrary finite vertex sets -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}
variable {a b c d r s : ℕ} {t : I}

def Width (X : Matrix I J ℤ) (r : ℕ) := ∀ i j, (X i j).natAbs ≤ 2^r

omit [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J] in
theorem Width.weaken (h : Width X r) (z : r ≤ s) : Width X s :=
  fun i j => (h i j).trans (Nat.pow_le_pow_right (by decide) z)

omit [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J] in
theorem cast_width (h : ∀ i j, U i j ≤ 2^r) : Width (ints U) r :=
  fun i j => by simpa only [ints_apply,Int.natAbs_natCast] using h i j

omit [LinearOrder I] [LinearOrder J] [Fintype I] in
theorem Width.mul {Z : Matrix J K ℤ} (h : Width X r) (z : Width Z s) :
    Width (X*Z) (Fintype.card J+(r+s)) := by
  intro i j
  rw [Matrix.mul_apply]
  have e (l : J) : (X i l * Z l j).natAbs ≤ 2^(r+s) := by
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul (h i l) (z l j)
  refine (Int.natAbs_sum_le ..).trans ((Finset.sum_le_sum fun l _ => e l).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,pow_add (2:ℕ) (Fintype.card J)]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

omit [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J] in
theorem Width.block (hX : Width X r) (g : I → ℕ) (h : J → ℕ) (i : ℕ) :
    Width (part g h i X) r := fun x y => hX x.val y.val

theorem Growth.first (u : Growth A a b) (t : I) : Width (ints (firstFactor A t)) (b+a+1) :=
  cast_width (fun i j => (factor_right A t i j).trans (u.identity_add _ _))

theorem Growth.last (u : Growth A a b) (t : I) : Width (ints (lastFactor A t)) (b+a+1) :=
  cast_width (fun i j => (factor_left A t j i).trans (u.identity_add _ _))

end WilliamsSSE.Paper.Prescription
