import Paper.ListLengths

/-! # A family with an exponential minimum lag -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}

abbrev V (t : ℕ) := Fin 3 ⊕ Fin t

abbrev x {t : ℕ} : V t := .inl 0
abbrev y {t : ℕ} : V t := .inl 1
abbrev z {t : ℕ} : V t := .inl 2
abbrev extra {t : ℕ} (j : Fin t) : V t := .inr j

def core (h : ℕ) : Matrix (Fin 3) (Fin 3) ℕ := !![1,1,h;0,1,1;0,0,1]
def G (t a h : ℕ) : Matrix (V t) (V t) ℕ := Matrix.of fun i j =>
  match i,j with
  | .inl u,.inl v => core h u v
  | .inl u,.inr _ => if u = 0 then a else 0
  | .inr _,.inl v => if v = 2 then 1 else 0
  | .inr u,.inr v => if u < v then 1 else 0

abbrev base := G 0 0 0
def paths (t a h : ℕ) := h+a*(2^t-1)

theorem card (t : ℕ) : Fintype.card (V t) = t+3 := by
  simp [V,Nat.add_comm]

theorem binary (ht : h ≤ 1) (ha : a ≤ 1) (i j : V t) : G t a h i j ≤ 1 := by
  rcases i with i|i <;> rcases j with j|j
  · fin_cases i <;> fin_cases j <;> simp [G,core,ht]
  all_goals
    simp [G]
    split <;> omega

theorem full (ha : 0 < a ∨ t = 0) (i : V t) :
    (∃ j, G t a h i j ≠ 0) ∧ (∃ j, G t a h j i ≠ 0) := by
  rcases i with i|i
  · have eq : G t a h (.inl i) (.inl i) = 1 := by fin_cases i <;> rfl
    exact ⟨⟨.inl i, by rw [eq]; decide⟩,⟨.inl i, by rw [eq]; decide⟩⟩
  · have p := i.isLt
    exact ⟨⟨z,one_ne_zero⟩,⟨x,show a ≠ 0 from by omega⟩⟩

variable {J : Type} (U : Matrix (V t) J ℕ) (j : J)
theorem row_x : (G t a h * U) x j =
    U x j + U y j + h*U z j + a * ∑ i, U (extra i) j := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,G,x,y,z,extra,
    core,Finset.mul_sum,add_assoc]

theorem row_y : (G t a h * U) y j = U y j + U z j := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,G,y,z,core]

theorem row_z : (G t a h * U) z j = U z j := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,G,z,core]

theorem row_extra (i : Fin t) : (G t a h * U) (extra i) j =
    U z j + ∑ v, if i < v then U (extra v) j else 0 := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,G,extra,z,ite_mul]

variable (M : Matrix J (V 0) ℕ) (i : J)

theorem col_x : (M * base) i x = M i x := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,G,base,x,core]

theorem col_y : (M * base) i y = M i x + M i y := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,G,base,x,y,core]

theorem col_z : (M * base) i z = M i y + M i z := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,G,base,y,z,core]

end WilliamsSSE.Paper.Words.Long
