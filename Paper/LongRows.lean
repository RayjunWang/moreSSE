import Paper.LongGraph

/-! # The intertwining equations at the extra vertices -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}

theorem suffix_sum (c : ℕ) (u : Fin t → ℕ)
    (h : ∀ i, u i = c + ∑ j, if i < j then u j else 0) :
    (∑ i, u i) + c = 2^t*c := by
  induction t with
  | zero => simp
  | succ t ih =>
    have b := ih (fun i => u i.succ) (fun i => by
      simpa only [Fin.sum_univ_succ,Fin.not_lt_zero,if_false,zero_add,Fin.succ_lt_succ_iff]
        using h i.succ)
    have a := h 0
    rw [Fin.sum_univ_succ] at a
    simp only [lt_self_iff_false,if_false,zero_add,Fin.succ_pos,if_true] at a
    rw [Fin.sum_univ_succ,a,pow_succ]
    linarith

theorem triangular (c : ℕ) (u : Fin t → ℕ)
    (h : ∀ i, u i = c + ∑ j, if i < j then u j else 0) :
    (∑ i, u i) = (2^t-1)*c := by
  have a := suffix_sum c u h
  rw [Nat.sub_mul,one_mul]
  omega

variable {U : Matrix (V t) (V 0) ℕ}

structure Shape (a h : ℕ) (U : Matrix (V t) (V 0) ℕ) : Prop where
  zx : U z x = 0
  zy : U z y = 0
  yx : U y x = 0
  yy : U y y = U z z
  ex : ∀ i, U (extra i) x = 0
  ey : ∀ i, U (extra i) y = 0
  ez : ∑ i, U (extra i) z = (2^t-1)*U z z
  xx : U x x = U z z
  xy : U x y = U y z + paths t a h * U z z

theorem vanish (u : Fin t → ℕ) (e : ∀ i, u i = ∑ j, if i < j then u j else 0) :
    ∀ i, u i = 0 := by
  have h := triangular 0 u (fun i => by rw [zero_add]; exact e i)
  rw [mul_zero] at h
  exact fun i => Nat.eq_zero_of_le_zero (h ▸ single_le_sum
    (f:=u) (fun j _ => Nat.zero_le _) (mem_univ i))

theorem shape (p : G t a h * U = U * base) : Shape a h U := by
  have r (i : V t) (j : V 0) := congrArg (fun M : Matrix (V t) (V 0) ℕ => M i j) p
  have zx : U z x = 0 := by
    have q := r z y
    change (G t a h * U) z y = (U * base) z y at q
    rw [row_z,col_y] at q
    omega
  have zy : U z y = 0 := by
    have q := r z z
    change (G t a h * U) z z = (U * base) z z at q
    rw [row_z,col_z] at q
    omega
  have yx : U y x = 0 := by
    have q := r y y
    change (G t a h * U) y y = (U * base) y y at q
    rw [row_y,col_y,zy] at q
    omega
  have yy : U y y = U z z := by
    have q := r y z
    change (G t a h * U) y z = (U * base) y z at q
    rw [row_y,col_z] at q
    omega
  have ex : ∀ i, U (extra i) x = 0 := by
    apply vanish (fun i => U (extra i) x)
    intro i
    have q := r (extra i) x
    change (G t a h * U) (extra i) x = (U * base) (extra i) x at q
    rw [row_extra,col_x,zx,zero_add] at q
    exact q.symm
  have ey : ∀ i, U (extra i) y = 0 := by
    apply vanish (fun i => U (extra i) y)
    intro i
    have q := r (extra i) y
    change (G t a h * U) (extra i) y = (U * base) (extra i) y at q
    rw [row_extra,col_y,zy,ex,zero_add,zero_add] at q
    exact q.symm
  have ez : ∑ i, U (extra i) z = (2^t-1)*U z z := by
    apply triangular (U z z) (fun i => U (extra i) z)
    intro i
    have q := r (extra i) z
    change (G t a h * U) (extra i) z = (U * base) (extra i) z at q
    rw [row_extra,col_z,ey,zero_add] at q
    exact q.symm
  refine ⟨zx,zy,yx,yy,ex,ey,ez,?_,?_⟩
  · have q := r x y
    change (G t a h * U) x y = (U * base) x y at q
    simp only [row_x,col_y,zy,yy,ey,sum_const_zero,mul_zero] at q
    omega
  · have q := r x z
    change (G t a h * U) x z = (U * base) x z at q
    rw [row_x,col_z,ez] at q
    unfold paths
    rw [add_mul,mul_assoc]
    omega

end WilliamsSSE.Paper.Words.Long
