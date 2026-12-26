import Paper.Oscillation

/-!
# Real eigenvectors and signed lag pairs

The argument works over the reals. Positivity of a common power gives
both domination of real eigenvalues and simplicity of the Perron line.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Oscillation
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J]
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {R : Matrix I J ℝ} {S : Matrix J I ℝ}
  {x y : I → ℝ} {u v : J → ℝ} {r s : ℝ}

theorem power_left [DecidableEq I] (h : x ᵥ* P = r • x) (n : ℕ) :
    x ᵥ* P^n = r^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← vecMul_vecMul,ih,smul_vecMul,h,smul_smul,← pow_succ]

theorem power_right [DecidableEq I] (h : P *ᵥ x = r • x) (n : ℕ) :
    P^n *ᵥ x = r^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,h,smul_smul,pow_succ]

theorem highest [Nonempty I] (hy : ∀ i, 0 < y i) (x : I → ℝ) :
    ∃ (j : I) (a : ℝ), x j = a*y j ∧ ∀ i, x i ≤ a*y i := by
  obtain ⟨j,_,h⟩ := exists_max_image univ (fun i => x i / y i) univ_nonempty
  exact ⟨j,x j/y j,(div_mul_cancel₀ _ (hy j).ne').symm,
    fun i => (div_le_iff₀ (hy i)).mp (h i (mem_univ i))⟩

theorem dominance_pos [Nonempty I] (hp : ∀ i j, 0 ≤ P i j)
    (hy : ∀ i, 0 < y i) (e : y ᵥ* P = s • y)
    (f : x ᵥ* P = r • x) (a : ∃ j, 0 < x j) : r ≤ s := by
  obtain ⟨j,b,w,h⟩ := highest hy x
  obtain ⟨k,hk⟩ := a
  have hb : 0 < b := pos_of_mul_pos_left (hk.trans_le (h k)) (hy k).le
  have v : (x ᵥ* P) j ≤ b * (y ᵥ* P) j := by
    simp only [vecMul,dotProduct,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i) (hp i j)
  rw [f,e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,w,mul_left_comm b] at v
  exact le_of_mul_le_mul_right v (mul_pos hb (hy j))

theorem dominance [Nonempty I] (hp : ∀ i j, 0 ≤ P i j)
    (hy : ∀ i, 0 < y i) (e : y ᵥ* P = s • y)
    (f : x ᵥ* P = r • x) (a : x ≠ 0) : r ≤ s := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp a
  change x k ≠ 0 at hk
  rcases hk.lt_or_gt with z|z
  · have h : (-x) ᵥ* P = r • (-x) := by rw [neg_vecMul,f,smul_neg]
    exact dominance_pos hp hy e h ⟨k,neg_pos.mpr z⟩
  · exact dominance_pos hp hy e f ⟨k,z⟩

theorem simple [Nonempty I] (hp : ∀ i j, 0 < P i j)
    (hy : ∀ i, 0 < y i) (e : y ᵥ* P = r • y) (f : x ᵥ* P = r • x) :
    ∃ a : ℝ, x = a • y := by
  obtain ⟨j,b,w,h⟩ := highest hy x
  refine ⟨b,funext fun i => ?_⟩
  apply le_antisymm (h i)
  by_contra! q
  have v : (x ᵥ* P) j < b * (y ᵥ* P) j := by
    simp only [vecMul,dotProduct,mul_sum]
    apply sum_lt_sum
    · intro k _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h k) (hp k j).le
    · exact ⟨i,mem_univ _,by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right q (hp i j)⟩
  rw [f,e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,w,mul_left_comm b] at v
  exact lt_irrefl _ v

theorem transported (h : x ᵥ* P = r • x) (e : P * R = R * Q) :
    (x ᵥ* R) ᵥ* Q = r • (x ᵥ* R) := by
  rw [vecMul_vecMul,← e,← vecMul_vecMul,h,smul_vecMul]

theorem transported_ne [DecidableEq I] {l : ℕ}
    (h : x ᵥ* P = r • x) (a : x ≠ 0) (b : 0 < r) (e : R * S = P^l) :
    x ᵥ* R ≠ 0 := by
  intro f
  have n := congrArg (fun z => z ᵥ* S) f
  rw [vecMul_vecMul,e,power_left h,zero_vecMul] at n
  exact smul_ne_zero (pow_pos b _).ne' a n

theorem common [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J] {l q : ℕ}
    (p : ∀ i j, 0 ≤ P i j) (b : ∀ i j, 0 ≤ Q i j)
    (px : x ᵥ* P = r • x) (qu : u ᵥ* Q = s • u)
    (hx : ∀ i, 0 < x i) (hu : ∀ j, 0 < u j) (hr : 0 < r) (hs : 0 < s)
    (a : P*R=R*Q) (c : Q*S=S*P) (f : R*S=P^l) (g : S*R=Q^l)
    (hp : ∀ i j, 0 < (P^q) i j) (hb : ∀ i j, 0 < (Q^q) i j) :
    r=s ∧ ∃ d d' : ℝ, x ᵥ* R = d • u ∧ u ᵥ* S = d' • x ∧ d*d'=r^l := by
  have xn : x ≠ 0 := Function.ne_iff.mpr ⟨Classical.arbitrary I,(hx _).ne'⟩
  have un : u ≠ 0 := Function.ne_iff.mpr ⟨Classical.arbitrary J,(hu _).ne'⟩
  have e := transported px a
  have t := transported qu c
  have v := le_antisymm (dominance b hu qu e (transported_ne px xn hr f))
    (dominance p hx px t (transported_ne qu un hs g))
  subst s
  obtain ⟨d,m⟩ := simple hb hu (power_left qu q) (power_left e q)
  obtain ⟨d',n⟩ := simple hp hx (power_left px q) (power_left t q)
  refine ⟨rfl,d,d',m,n,?_⟩
  have w : (d*d') • x = r^l • x := by
    rw [← smul_smul,← n,← smul_vecMul,← m,vecMul_vecMul,f,power_left px]
  exact smul_left_injective ℝ xn w

end WilliamsSSE.Paper.Oscillation
end
