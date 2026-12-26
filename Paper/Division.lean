import Paper.Space
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Division by a short product of dyadics

All computations use naturals. The geometric product at depth l
has denominator D^(2^l). Its floor is corrected by at most one.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Space.Division

def numerator (D z : ℕ) : ℕ → ℕ
  | 0 => 1
  | l+1 => numerator D z l * (D^(2^l) + z^(2^l))

variable {D z y x b l j : ℕ}

theorem exact_product (e : y+z=D) (l : ℕ) :
    y * numerator D z l + z^(2^l) = D^(2^l) := by
  induction l with
  | zero => simpa [numerator] using e
  | succ l ih =>
    rw [numerator,pow_succ,pow_mul,pow_mul,← mul_assoc]
    have h (u v w : ℕ) (hu : u+v=w) : u * (w+v) + v^2 = w^2 := by
      subst w
      ring
    exact h _ _ _ ih

theorem error (hd : 0 < D) (hz : 2*z ≤ D) (hx : x < 2^b) (hl : b+2 ≤ 2^l) :
    4 * x * z^(2^l) < D^(2^l) := by
  have h : 4*x < 2^(2^l) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2) hl)
    rw [pow_add,mul_comm _ (2^2)]
    exact Nat.mul_lt_mul_of_pos_left hx (by decide)
  by_cases u : z = 0
  · rw [u,zero_pow (by positivity : (2:ℕ)^l ≠ 0),mul_zero]
    exact pow_pos hd _
  have p := Nat.mul_lt_mul_of_pos_right h (pow_pos (Nat.pos_of_ne_zero u) (2^l))
  rw [← mul_pow] at p
  exact p.trans_le (Nat.pow_le_pow_left hz _)

def trial (x D z l : ℕ) := (x * numerator D z l) / (D^(2^l))

theorem near (hy : 0 < y) (e : y+z=D) (hz : 2*z ≤ D)
    (hx : x < 2^b) (hl : b+2 ≤ 2^l) :
    trial x D z l ≤ x/y ∧ x/y ≤ trial x D z l + 1 := by
  let p := D^(2^l)
  let q := trial x D z l
  have hd : 0 < D := by omega
  have hp : 0 < p := pow_pos hd _
  have he : (x*numerator D z l)*y + x * z^(2^l) = x*p := by
    rw [mul_assoc,mul_comm (numerator D z l),← mul_add,exact_product e]
  have hv : x * z^(2^l) < p := by
    have v := error hd hz hx hl
    rw [mul_assoc] at v
    unfold p
    omega
  constructor
  · apply (Nat.le_div_iff_mul_le hy).mpr
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [mul_right_comm]
    have v : q * p ≤ x * numerator D z l := Nat.div_mul_le_self _ _
    exact (Nat.mul_le_mul_right y v).trans (he ▸ Nat.le_add_right _ _)
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hy).mpr
    apply Nat.lt_of_mul_lt_mul_right (a := p)
    have hv' : x * numerator D z l < (q+1) * p := by
      rw [mul_comm (q+1)]
      exact Nat.lt_mul_div_succ _ hp
    have f := Nat.mul_lt_mul_of_pos_right hv' hy
    have v := hv.trans_le (Nat.le_mul_of_pos_right p hy)
    calc
      x * p = _ := he.symm
      _ < (q+1)*p*y+p*y := Nat.add_lt_add f v
      _ = (trial x D z l + 1).succ * y * p := by
        change _ = (q+1+1)*y*p
        ring

/-- One shift of the dyadic numerator and one multiplication test. -/
def divide (b x y : ℕ) : ℕ :=
  let D := 2^(Nat.log 2 y + 1)
  let q := trial x D (D-y) (Nat.clog 2 (b+2))
  if (q+1)*y ≤ x then q+1 else q

theorem scale (hy : 0 < y) :
    y + (2^(Nat.log 2 y + 1)-y) = 2^(Nat.log 2 y + 1) ∧
    2 * (2^(Nat.log 2 y + 1)-y) ≤ 2^(Nat.log 2 y + 1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1<2) y
  have k := Nat.pow_log_le_self 2 hy.ne'
  rw [pow_succ] at h ⊢
  omega

theorem divide_eq (hy : 0 < y) (hx : x < 2^b) : divide b x y = x/y := by
  have h := near hy (scale hy).1 (scale hy).2 hx
    (Nat.le_pow_clog (by decide : 1<2) (b+2))
  simp only [divide,← Nat.le_div_iff_mul_le hy]
  split <;> omega

theorem degree (b : ℕ) : 2^Nat.clog 2 (b+2) ≤ 2*(b+2) := by
  have a := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1 < b+2 by omega)
  generalize Nat.clog 2 (b+2) = l at *
  cases l with
  | zero => simp; omega
  | succ l => rw [Nat.pred_succ] at a; rw [pow_succ]; omega

theorem width (hy : 0 < y) (e : y+z = 2^j) (hj : j ≤ b)
    (hx : x < 2^b) (hl : 2^l ≤ 2*(b+2)) :
    (2^j)^(2^l) ≤ 2^(2*b*(b+2)) ∧
    x * numerator (2^j) z l < 2^(b+2*b*(b+2)) := by
  have hv : (2^j)^(2^l) ≤ 2^(2*b*(b+2)) := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    exact (Nat.mul_le_mul hj hl).trans_eq (by ring)
  have hn : numerator (2^j) z l ≤ (2^j)^(2^l) :=
    (Nat.le_mul_of_pos_left _ hy).trans
      ((Nat.le_add_right _ _).trans_eq (exact_product e l))
  refine ⟨hv,?_⟩
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (hn.trans hv)).trans_lt
    (Nat.mul_lt_mul_of_pos_right hx (by positivity))

end WilliamsSSE.Paper.Space.Division
