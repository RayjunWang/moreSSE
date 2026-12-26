import Paper.LongStep

/-! # Explicit words attaining the exponential length -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}

def shortR : Matrix (V 0) (V 0) ℕ :=
  Matrix.of fun i j => match i,j with
  | .inl u, .inl v => startR 0 u v
  | _, _ => 0

def shortS (h : ℕ) : Matrix (V 0) (V 0) ℕ :=
  Matrix.of fun i j => match i,j with
  | .inl u, .inl v => if u = 0 ∧ v = 2 then h else startS u v
  | _, _ => 0

theorem short (a h : ℕ) : steps (G 0 a (h+1)) (G 0 a h) 1 := by
  apply steps.single (R:=shortR) (S:=shortS h)
  all_goals
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> try exact Fin.elim0 (by assumption)
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,G,core,shortR,shortS,
        startR,startS,add_comm]

theorem simple (a h : ℕ) : steps (G 0 a h) base h := by
  induction h with
  | zero =>
    have e : G 0 a 0 = base := by
      ext i j
      rcases i with i|i <;> rcases j with j|j <;> try exact Fin.elim0 (by assumption)
      rfl
    rw [e]
    exact .empty _
  | succ h ih =>
    simpa only [Nat.add_comm 1 h] using (short a h).concat ih

theorem drop (t a h : ℕ) :
    paths (t+1) a (h+1) = 1 + paths t (2*a) (h+a) := by
  unfold paths
  rw [pow_succ,show 2^t*2-1=(2^t-1)*2+1 by
    have : 0 < 2^t := by positivity
    omega]
  ring

theorem upper (t a h : ℕ) (ha : 0 < a) (hh : 0 < h) :
    steps (G t a h) base (paths t a h) := by
  induction t generalizing a h with
  | zero => simpa only [paths,pow_zero, Nat.sub_self, mul_zero, add_zero] using simple a h
  | succ t ih =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 hh).elim
    | succ h =>
      rw [drop]
      exact (remove t a h).concat (ih (2*a) (h+a) (by omega) (by omega))

end WilliamsSSE.Paper.Words.Long
