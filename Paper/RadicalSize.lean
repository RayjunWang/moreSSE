import Paper.RadicalIntegral

/-! # Size estimates for both unipotent directions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Radical
open Module
variable {R : Type} [Ring R] [Algebra ℚ R] {J : Ideal R}
  {x y : R} {c : Dual ℚ R} {a b : ℚ} {u : Rˣ} {n h : ℕ}
variable {A : Fin n → R} {f : Fin n → Dual ℚ R} {i j : Fin n}
  {U G : Type} [Group U] [Group G] [Finite G]
variable {B C T : ℕ}

def Bound (f : Fin n → Dual ℚ R) (x : R) (B : ℕ) := ∀ i, |f i x| ≤ (B:ℚ)
def Table (f : Fin n → Dual ℚ R) (A : Fin n → R) (T : ℕ) :=
  ∀ i j, Bound f (A i*A j) T

theorem Bound.add (m : Bound f x B) (v : Bound f y C) : Bound f (x+y) (B+C) := by
  intro i
  rw [map_add,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (m _) (v _))

theorem Bound.neg (m : Bound f x B) : Bound f (-x) B :=
  fun i => by rw [map_neg,abs_neg];exact m i

theorem Chart.left (t : Chart J A f) (v : y ∈ J) (q : Bound f y C)
    (u : Table f A T) (i : Fin n) : Bound f (A i*y) (n*C*T) := by
  intro j
  conv => lhs; rw [← t.expand y v]
  rw [Finset.mul_sum,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, (C:ℚ)*T := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_smul_comm,map_smul,smul_eq_mul,abs_mul]
      exact mul_le_mul (q _) (u i k j) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

theorem Chart.mul (t : Chart J A f) (l : x ∈ J) (v : y ∈ J)
    (p : Bound f x B) (q : Bound f y C) (u : Table f A T) :
    Bound f (x*y) (n*n*B*T*C) := by
  intro j
  conv => lhs; rw [← t.expand x l]
  rw [Finset.sum_mul,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, (B:ℚ)*(n*C*T:ℕ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [smul_mul_assoc,map_smul,smul_eq_mul,abs_mul]
      exact mul_le_mul (p _) (t.left v q u k j) (abs_nonneg _) (by positivity)
    _ = _ := by simp;ring

def scale (n B T : ℕ) := B+n*n*B*T+1
def height (n B T h : ℕ) := scale n B T ^ h

def series (x : R) : ℕ → R
  | 0 => 0
  | k+1 => -(x + x*series x k)

omit [Algebra ℚ R] in
theorem series_mem (l : x ∈ J) (h : ℕ) : series x h ∈ J := by
  induction h with
  | zero => exact J.zero_mem
  | succ k ih => exact J.neg_mem (J.add_mem l (J.mul_mem_left _ ih))

theorem series_bound (t : Chart J A f) (u : Table f A T)
    (l : x ∈ J) (q : Bound f x B) (h : ℕ) : Bound f (series x h) (height n B T h) := by
  induction h with
  | zero => intro i; simp [series,height]
  | succ k ih =>
    have w := (q.add (t.mul l (series_mem l k) q ih u)).neg
    have p : 1 ≤ height n B T k := Nat.one_le_pow _ _ (Nat.succ_pos _)
    intro i
    apply (w i).trans
    apply Nat.cast_le.mpr
    conv_rhs => rw [height,pow_succ',← height,scale,add_mul,add_mul,one_mul]
    have b := Nat.le_mul_of_pos_right B p
    omega

end WilliamsSSE.Paper.Radical
end
