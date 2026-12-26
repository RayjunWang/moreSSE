import Paper.Walk

/-!
# Uniform entry estimates for enrollment

The two sides of a move are bounded separately. In particular the large
factor recorded before the second multiplication is covered by the estimate.
-/
set_option autoImplicit false

namespace SSEID.Enrollment

open Matrix
open scoped Matrix

variable {d : ℕ}

def vectorBound (u : Vector d) (L : ℤ) : Prop :=
  ∀ i, 1 ≤ u i ∧ u i ≤ L

def noiseBound (E : Square d) (L : ℤ) : Prop :=
  ∀ i j, -L < E i j ∧ E i j < L

def vecLimit (p : Params) (a : ℕ) : ℤ := 2 ^ (p.lam + 1 + a)
def errLimit (p : Params) (a : ℕ) : ℤ := 2 ^ (p.lam + 2 * a)

structure Bounded (p : Params) (a : ℕ) (s : State d) : Prop where
  first : vectorBound s.u (vecLimit p a)
  second : vectorBound s.v (vecLimit p a)
  error : noiseBound s.noise (errLimit p a)

variable {p : Params} {a : ℕ} {s : State d} {e : Move d}

private theorem twice_vec : vecLimit p (a + 1) = 2 * vecLimit p a := by
  unfold vecLimit
  rw [← Nat.add_assoc, pow_succ, mul_comm]

private theorem four_err : errLimit p (a + 1) = 2 * (2 * errLimit p a) := by
  unfold errLimit
  rw [show p.lam + 2*(a+1) = p.lam + 2*a + 2 by omega, pow_add]
  ring

private theorem vector_left (b : Bounded p a s) (ok : s.eligible e) :
    vectorBound (e.left *ᵥ s.u) (vecLimit p (a+1)) := by
  intro i
  rw [twice_vec, Move.left_apply]
  have hi := b.first i
  have hj := b.first e.j
  split
  · rename_i he
    subst i
    have hh := ok.2
    cases hc : e.neg <;> simp [Move.sign, hc] at hh ⊢ <;> omega
  · omega

private theorem vector_right (b : Bounded p a s) (ok : s.eligible e) :
    vectorBound (s.v ᵥ* e.right) (vecLimit p (a+1)) := by
  intro j
  rw [twice_vec, Move.right_apply]
  have hj := b.second j
  have hi := b.second e.i
  split
  · rename_i he
    subst j
    have hh := ok.2
    cases hc : e.neg <;> simp [Move.sign, hc] at hh ⊢ <;> omega
  · omega

private theorem noise_left {E : Square d} {L : ℤ} (b : noiseBound E L) (e : Move d) :
    noiseBound (e.left * E) (2 * L) := by
  intro i j
  have hi := b i j
  have hj := b e.j j
  unfold Move.left
  by_cases he : i = e.i
  · subst i
    rw [transvection_mul_apply_same]
    cases hc : e.neg <;> simp [Move.sign, hc] <;> omega
  · rw [transvection_mul_apply_of_ne _ _ _ _ he]
    omega

private theorem noise_right {E : Square d} {L : ℤ} (b : noiseBound E L) (e : Move d) :
    noiseBound (E * e.right) (2 * L) := by
  intro i j
  have hj := b i j
  have hi := b i e.i
  unfold Move.right
  by_cases he : j = e.j
  · subst j
    rw [mul_transvection_apply_same]
    cases hc : e.neg <;> simp [Move.sign, hc] <;> omega
  · rw [mul_transvection_apply_of_ne _ _ _ _ he]
    omega

theorem Bounded.left (b : Bounded p a s) (ok : s.eligible e) :
    Bounded p (a+1) (s.left e) := by
  refine ⟨vector_left b ok, ?_, ?_⟩
  · intro i
    rw [twice_vec]
    change 1 ≤ s.v i ∧ s.v i ≤ _
    have := b.second i
    omega
  · intro i j
    rw [four_err]
    change _ < (e.left * s.noise) i j ∧ (e.left * s.noise) i j < _
    have := noise_left b.error e i j
    omega

theorem Bounded.right (b : Bounded p a s) (ok : s.eligible e) :
    Bounded p (a+1) (s.right e) := by
  refine ⟨?_, vector_right b ok, ?_⟩
  · intro i
    rw [twice_vec]
    change 1 ≤ s.u i ∧ s.u i ≤ _
    have := b.first i
    omega
  · intro i j
    rw [four_err]
    change _ < (s.noise * e.right) i j ∧ (s.noise * e.right) i j < _
    have := noise_right b.error e i j
    omega

theorem Bounded.update (b : Bounded p a s) (ok : s.eligible e) :
    Bounded p (a+1) (s.update e) := by
  refine ⟨vector_left b ok, vector_right (s := s) b ok, ?_⟩
  rw [four_err]
  exact noise_right (noise_left b.error e) e

def positiveWidth (b : ℕ) (A : Square d) : Prop :=
  ∀ i j, 0 < A i j ∧ A i j < 2 ^ b

def unsignedWidth (b : ℕ) (A : Square d) : Prop :=
  ∀ i j, 0 ≤ A i j ∧ A i j < 2 ^ b

theorem Bounded.mat (b : Bounded p a s) (ha : a ≤ p.lam) :
    positiveWidth p.b (s.mat p.scale) := by
  intro i j
  have hM : (0 : ℤ) < p.scale := by exact_mod_cast p.scale_pos
  have he : errLimit p a ≤ (p.scale : ℤ) := by
    unfold errLimit Params.scale
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hu : vecLimit p a ≤ (2 : ℤ) ^ (2 * p.lam + 1) := by
    unfold vecLimit
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hi := b.first i
  have hj := b.second j
  have hp := b.error i j
  have h₀ : 1 ≤ s.u i * s.v j :=
    one_le_mul_of_one_le_of_one_le hi.1 hj.1
  have h₁ : s.u i * s.v j ≤ ((2 : ℤ) ^ (2*p.lam+1)) ^ 2 := by
    rw [sq]
    exact mul_le_mul (hi.2.trans hu) (hj.2.trans hu) (by omega) (by positivity)
  have h₂ : (p.scale : ℤ) * ((2 : ℤ) ^ (2*p.lam+1)) ^ 2 + p.scale < 2^p.b := by
    exact_mod_cast p.entry_capacity
  have hlo := mul_le_mul_of_nonneg_left h₀ hM.le
  have hhi := mul_le_mul_of_nonneg_left h₁ hM.le
  rw [mul_one] at hlo
  simp only [State.mat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  omega

theorem positiveWidth.unsigned {b : ℕ} {A : Square d} (h : positiveWidth b A) :
    unsignedWidth b A := fun i j => ⟨(h i j).1.le, (h i j).2⟩

theorem Bounded.factors (b : Bounded p a s) (ok : s.eligible e) (ha : a < p.lam) :
    unsignedWidth p.b (s.R e p.scale) ∧ unsignedWidth p.b (s.S e p.scale) := by
  have small : unsignedWidth p.b e.small := by
    have hb : (1 : ℤ) < 2 ^ p.b := one_lt_pow₀ (by norm_num) p.b_pos.ne'
    intro i j
    rcases e.small_range ok.1 i j with h|h <;> omega
  unfold State.R State.S
  by_cases ht : e.neg = true
  · rw [if_pos ht, if_pos ht]
    exact ⟨((b.right ok).mat ha).unsigned, small⟩
  · rw [if_neg ht, if_neg ht]
    exact ⟨small, ((b.left ok).mat ha).unsigned⟩

end SSEID.Enrollment
