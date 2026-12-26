import Paper.LongGraph

/-! # Removing the first extra vertex in a single step -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}

def startR (h : ℕ) : Matrix (Fin 3) (Fin 3) ℕ := !![1,1,h;0,1,0;0,0,1]
def startS : Matrix (Fin 3) (Fin 3) ℕ := !![1,0,0;0,1,1;0,0,1]

def right (t a h : ℕ) : Matrix (V (t+1)) (V t) ℕ := Matrix.of fun i j =>
  match i,j with
  | .inl u,.inl v => startR h u v
  | .inl u,.inr _ => if u = 0 then a else 0
  | .inr _,.inl v => if v = 2 then 1 else 0
  | .inr u,.inr v => if u < v.succ then 1 else 0

def left (t a : ℕ) : Matrix (V t) (V (t+1)) ℕ := Matrix.of fun i j =>
  match i,j with
  | .inl u,.inl v => startS u v
  | .inl u,.inr v => if u = 0 ∧ v = 0 then a else 0
  | .inr _,.inl _ => 0
  | .inr u,.inr v => if u.succ = v then 1 else 0

theorem remove_rs (t a h : ℕ) :
    right t a h * left t a = G (t+1) a (h+1) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,right,left,G,core,
        startR,startS,add_comm]
  · cases j using Fin.cases with
    | zero =>
      simp [Matrix.mul_apply,Fintype.sum_sum_type,right,left,G,startR]
      fin_cases i <;> simp
    | succ j =>
      simp [Matrix.mul_apply,Fintype.sum_sum_type,right,left,G,mul_ite]
  · fin_cases j <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,right,left,
      G,startS]
  · cases j using Fin.cases <;>
      simp [Matrix.mul_apply,Fintype.sum_sum_type,right,left,G,mul_ite]

theorem remove_sr (t a h : ℕ) :
    left t a * right t a h = G t (2*a) (h+a) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,right,left,G,core,
        startR,startS]
  · fin_cases i <;>
      simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,right,left,G,startS,two_mul]
  · simp [Matrix.mul_apply,Fintype.sum_sum_type,right,left,G]
  · simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,right,left,G]
    rw [sum_eq_single i]
    · simp
    · intro u _ ne
      simp [Ne.symm ne]
    · simp

theorem remove (t a h : ℕ) :
    steps (G (t+1) a (h+1)) (G t (2*a) (h+a)) 1 :=
  steps.single (remove_rs t a h) (remove_sr t a h)

end WilliamsSSE.Paper.Words.Long
