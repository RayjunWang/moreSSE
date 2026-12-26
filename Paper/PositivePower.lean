import Paper.Oscillation
import Paper.Decay

/-!
# From a positive power to a bound on the sign of a large column
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Oscillation
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J]
  {H : Matrix I I ℝ} {R : Matrix I J ℝ} {x w z : I → ℝ} {j : I}
  {K m b : ℕ} {r : ℝ}

structure Positive (H : Matrix I I ℝ) (x : I → ℝ) (r : ℝ) (j : I) (K : ℕ) : Prop where
  low : ∀ i k, 1 ≤ H i k
  high : ∀ i k, H i k ≤ K
  pos : ∀ i, 0 < x i
  top : x j = 1
  le : ∀ i, x i ≤ 1
  rate : 0 < r
  eigen : H *ᵥ x = r • x

theorem Positive.row (p : Positive H x r j K) (i : I) :
    ∑ k, x k ≤ r*x i ∧ r*x i ≤ K * ∑ k, x k := by
  have e : r*x i = ∑ k, H i k*x k := (congrFun p.eigen i).symm
  rw [e,mul_sum]
  exact ⟨sum_le_sum (fun k _ => le_mul_of_one_le_left (p.pos k).le (p.low i k)),
    sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (p.high i k) (p.pos k).le)⟩

theorem Positive.total (p : Positive H x r j K) : r ≤ K * ∑ k, x k := by
  simpa only [p.top,mul_one] using (p.row j).2

theorem Positive.one (p : Positive H x r j K) : (1:ℝ) ≤ K :=
  (p.low j j).trans (p.high j j)

theorem Positive.bound (p : Positive H x r j K) (i : I) : 1 ≤ K * x i := by
  apply le_of_mul_le_mul_left _ p.rate
  rw [mul_one,mul_left_comm]
  exact p.total.trans (mul_le_mul_of_nonneg_left (p.row i).1 (Nat.cast_nonneg _))

theorem Positive.max (p : Positive H x r j K) : r ≤ Fintype.card I * (K:ℝ) := by
  have u : ∑ i, x i ≤ (Fintype.card I:ℝ) := by
    simpa using (sum_le_sum (s:=univ) (fun i _ => p.le i))
  rw [mul_comm]
  exact p.total.trans (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _))

theorem Positive.data (p : Positive H x r j K) :
    Data H x r ((↑(Fintype.card I * K^2):ℝ)⁻¹) j := by
  refine ⟨fun i k => zero_le_one.trans (p.low i k),p.rate,p.top,p.eigen,?_⟩
  intro i
  have u : r*x i ≤ (Fintype.card I:ℝ)*K :=
    (mul_le_of_le_one_right p.rate.le (p.le i)).trans p.max
  have c : (Fintype.card I:ℝ)*K ≤ ↑(Fintype.card I*K^2) := by
    simp only [Nat.cast_mul,pow_two]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) p.one)
      (Nat.cast_nonneg _)
  have v := u.trans c
  have w : 0 < (↑(Fintype.card I*K^2):ℝ) := (mul_pos p.rate (p.pos i)).trans_le v
  rw [inv_mul_le_iff₀ w]
  exact v.trans (le_mul_of_one_le_right w.le (p.low i j))

omit [Fintype I] in
theorem sum_size (h : ∀ i k, |R i k| ≤ 2^b) (i : I) :
    |(R *ᵥ (fun _ => 1)) i| ≤ Fintype.card J * (2:ℝ)^b := by
  simp only [mulVec,dotProduct,mul_one]
  have v := sum_le_sum (s:=univ) (fun k _ => h i k)
  exact (abs_sum_le_sum_abs _ _).trans (by simpa using v)

theorem Positive.first (p : Positive H x r j K) (h : ∀ i k, |R i k| ≤ 2^b) :
    Between x (R *ᵥ (fun _ => 1)) (-size K (Fintype.card J) b) (size K (Fintype.card J) b) := by
  intro i
  have v : |(R *ᵥ (fun _ => 1)) i| ≤ size K (Fintype.card J) b * x i := by
    refine (sum_size h i).trans ?_
    rw [size,show (K:ℝ)*Fintype.card J*2^b*x i =
      (Fintype.card J * (2:ℝ)^b) * (K*x i) by ring]
    exact le_mul_of_one_le_right (by positivity) (p.bound i)
  rw [neg_mul]
  exact abs_le.mp v

theorem scalar_size (hw : ∀ i, 0 < w i) (s : ∑ i, w i = 1)
    (hz : ∀ i, |z i| ≤ r) : |w ⬝ᵥ z| ≤ r := by
  unfold dotProduct
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    ∑ i, |w i * z i| ≤ ∑ i, w i * r := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_pos (hw i)]
      exact mul_le_mul_of_nonneg_left (hz i) (hw i).le
    _ = r := by rw [← sum_mul,s,one_mul]

theorem normalized (h : ∑ i, w i = 1) (r : ℝ) :
    (r • w) ⬝ᵥ (fun _ => 1) = r := by
  rw [smul_dotProduct]
  simp [dotProduct,h]

theorem time_sign [DecidableEq I] [Nonempty I] [Nonempty J]
    (p : Positive H x r j K)
    (hw : ∀ i, 0 < w i) (s : ∑ i, w i = 1) (e : w ᵥ* H = r • w)
    (h : ∀ i k, |R i k| ≤ 2^b)
    (witness : ((Fintype.card I:ℝ)*2^b)⁻¹ ≤ |w ⬝ᵥ (R *ᵥ (fun _ => 1))|)
    (i : I) :
    0 < (w ⬝ᵥ (R *ᵥ (fun _ => 1))) *
      (H^samples (Fintype.card I) K (Fintype.card J) b *ᵥ R *ᵥ (fun _ => 1)) i := by
  let k := samples (Fintype.card I) K (Fintype.card J) b
  obtain ⟨a,c,o,f⟩ := p.data.contract (p.first h) k
  have hk : 0 < K := by exact_mod_cast p.one
  have v : c-a < |w ⬝ᵥ (step H r)^[k] (R *ᵥ (fun _ => 1))| := by
    rw [f,fixed p.rate e]
    exact (decay Fintype.card_pos hk Fintype.card_pos b).trans_le witness
  have w₁ : w ⬝ᵥ x ≤ 1 := by
    calc
      _ ≤ ∑ i, w i := sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i).le (p.le i))
      _ = 1 := s
  have w₀ : 0 < w ⬝ᵥ x := Perron.positive_dot hw p.pos
  have u := sign o p.pos (fun t => (hw t).le) w₀ w₁ v i
  rw [fixed p.rate e,expanded,Pi.smul_apply,smul_eq_mul,mul_left_comm] at u
  exact pos_of_mul_pos_right u (inv_pos.mpr (pow_pos p.rate _)).le

end WilliamsSSE.Paper.Oscillation
end
