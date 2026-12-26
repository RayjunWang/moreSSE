import Paper.OrbitZero

/-! # Propagation once downstream coordinates are nonnegative -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}
variable {v : ℕ → J → ℝ} {a b : J → ℝ} {i l K t : ℕ}

def Drift (P : Matrix J J ℕ) (v : ℕ → J → ℝ) (N : ℕ) :=
  ∀ i ≥ N, realM P *ᵥ v i ≤ v (i+1)

omit [DecidableEq J] in
theorem positive_map (P : Matrix J J ℕ) (e : a ≤ b) :
    realM P *ᵥ a ≤ realM P *ᵥ b := by
  intro i
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (e j) (Nat.cast_nonneg (P i j))

theorem Drift.steps (p : Drift P v N) (s : N ≤ i) (l : ℕ) :
    (realM P)^l *ᵥ v i ≤ v (i+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ',← mulVec_mulVec,← add_assoc]
    exact (positive_map P ih).trans (p _ (by omega))

theorem Drift.later (p : Drift P v N) (s : N ≤ i) (w : 0 ≤ v i) (t : i ≤ l) :
    0 ≤ v l := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le t
  apply le_trans _ (p.steps s l)
  rw [realM_pow]
  simpa using positive_map (P^l) w

omit [DecidableEq J] in
theorem higher_weight (u : Weight (realM P) w r) (e : realM P *ᵥ a ≤ b) :
    r*(w ⬝ᵥ a) ≤ w ⬝ᵥ b := by
  have s : w ⬝ᵥ (realM P *ᵥ a) ≤ w ⬝ᵥ b :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (e i) (u.pos i).le)
  rwa [dotProduct_mulVec,u.mul,smul_dotProduct,smul_eq_mul] at s

omit [DecidableEq J] in
theorem Drift.rising (p : Drift P (phaseAt A y ι) N) (u : Weight (realM P) w r) :
    Rising (scalarSeq A y ι w r) N := by
  intro i t
  have h : 0 < r := zero_lt_one.trans_le u.rate
  rw [scalarSeq,scalarSeq,pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_inv_mul_iff₀ h]
  exact higher_weight u (p i t)

omit [DecidableEq J] in
theorem strict_mean (u : Weight (realM P) w r) (p : 0 ≤ a) (t : a ≠ 0) :
    0 < w ⬝ᵥ a := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp t
  exact sum_pos' (fun i _ => mul_nonneg (u.pos i).le (p i))
    ⟨i,mem_univ i,mul_pos (u.pos i) ((p i).lt_of_ne (Ne.symm h))⟩

end WilliamsSSE.Paper.Orbit
end
