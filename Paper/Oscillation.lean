import SSE

/-!
# An effective contraction estimate for the sign test

The interval [l,u] encloses z(i)/x(i). A shared positive column
removes a fixed proportion of its length on each application of H.
The proof keeps the diagonal factors on the two sides of the inequalities.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Oscillation
open Matrix Finset
variable {I : Type} [Fintype I]
  {H : Matrix I I ℝ} {x z w : I → ℝ} {r d l u : ℝ} {j : I}

structure Data (H : Matrix I I ℝ) (x : I → ℝ) (r d : ℝ) (j : I) : Prop where
  mat : ∀ i k, 0 ≤ H i k
  pos : 0 < r
  unit : x j = 1
  eigen : H *ᵥ x = r • x
  column : ∀ i, d * (r * x i) ≤ H i j

def Between (x z : I → ℝ) (l u : ℝ) : Prop := ∀ i, l*x i ≤ z i ∧ z i ≤ u*x i
def step (H : Matrix I I ℝ) (r : ℝ) (z : I → ℝ) := r⁻¹ • (H *ᵥ z)

theorem Data.lower (p : Data H x r d j) (h : ∀ i, l*x i ≤ z i) (i : I) :
    (l+d*(z j-l))*x i ≤ step H r z i := by
  have ht := h j
  rw [p.unit,mul_one] at ht
  have y := mul_le_mul_of_nonneg_right (p.column i) (sub_nonneg.mpr ht)
  have o : ∀ k ∈ univ, 0 ≤ H i k * (z k-l*x k) :=
    fun k _ => mul_nonneg (p.mat i k) (sub_nonneg.mpr (h k))
  have a := single_le_sum o (mem_univ j)
  rw [p.unit,mul_one] at a
  have c := y.trans a
  have v : ∑ k, H i k * (z k-l*x k) = (H *ᵥ z) i - l * (r*x i) := by
    have eq : (H *ᵥ x) i = r*x i := congrFun p.eigen i
    rw [← eq]
    simp only [mulVec,dotProduct,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm l]
  rw [v] at c
  change _ ≤ r⁻¹ * (H *ᵥ z) i
  rw [le_inv_mul_iff₀ p.pos]
  linear_combination c

theorem Data.upper (p : Data H x r d j) (h : ∀ i, z i ≤ u*x i) (i : I) :
    step H r z i ≤ (u+d*(z j-u))*x i := by
  have h' : ∀ i, -u*x i ≤ (-z) i := fun i => by
    rw [neg_mul,Pi.neg_apply]; exact neg_le_neg (h i)
  have v := p.lower h' i
  rw [step,mulVec_neg,smul_neg,Pi.neg_apply,Pi.neg_apply] at v
  unfold step
  linear_combination v

theorem Data.contract (p : Data H x r d j) (h : Between x z l u) (k : ℕ) :
    ∃ a b, Between x ((step H r)^[k] z) a b ∧ b-a = (1-d)^k * (u-l) := by
  induction k with
  | zero => exact ⟨l,u,h,by rw [pow_zero,one_mul]⟩
  | succ k ih =>
    obtain ⟨a,b,q,e⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨_,_,fun i => ⟨p.lower (fun t => (q t).1) i,p.upper (fun t => (q t).2) i⟩,?_⟩
    rw [pow_succ',mul_assoc,← e]
    ring

theorem fixed (p : 0 < r) (hw : w ᵥ* H = r • w) (k : ℕ) (z : I → ℝ) :
    w ⬝ᵥ ((step H r)^[k] z) = w ⬝ᵥ z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',step,dotProduct_smul,dotProduct_mulVec,hw,
      smul_dotProduct,inv_smul_smul₀ p.ne',ih]

theorem expanded [DecidableEq I] (k : ℕ) :
    (step H r)^[k] z = (r^k)⁻¹ • (H^k *ᵥ z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',step,ih,mulVec_smul,mulVec_mulVec,smul_smul,
      ← pow_succ',pow_succ r,_root_.mul_inv_rev]

theorem encompass (hw : ∀ i, 0 ≤ w i) (e : Between x z l u) :
    l * (w ⬝ᵥ x) ≤ w ⬝ᵥ z ∧ w ⬝ᵥ z ≤ u*(w ⬝ᵥ x) := by
  simp only [dotProduct,mul_sum]
  constructor
  · apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (e i).1 (hw i)
  · apply sum_le_sum
    intro i _
    rw [mul_left_comm u]
    exact mul_le_mul_of_nonneg_left (e i).2 (hw i)

theorem sign (e : Between x z l u) (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (c : 0 < w ⬝ᵥ x) (b : w ⬝ᵥ x ≤ 1) (h : u-l < |w ⬝ᵥ z|) (i : I) :
    0 < (w ⬝ᵥ z)*z i := by
  obtain ⟨v,t⟩ := encompass hw e
  have hn : l*x i ≤ u*x i := (e i).1.trans (e i).2
  have hb := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (le_of_mul_le_mul_right hn (hx i)))
  rw [mul_one,sub_mul] at hb
  by_cases hp : 0 ≤ w ⬝ᵥ z
  · rw [abs_of_nonneg hp] at h
    have hl : 0 < l := pos_of_mul_pos_left (by linarith : 0 < l*(w ⬝ᵥ x)) c.le
    exact mul_pos (by linarith [mul_pos hl c]) ((mul_pos hl (hx i)).trans_le (e i).1)
  · rw [abs_of_neg (lt_of_not_ge hp)] at h
    have hu : u < 0 := neg_of_mul_neg_left (by linarith : u*(w ⬝ᵥ x) < 0) c.le
    exact mul_pos_of_neg_of_neg (lt_of_not_ge hp) ((e i).2.trans_lt (mul_neg_of_neg_of_pos hu (hx i)))

end WilliamsSSE.Paper.Oscillation
end
