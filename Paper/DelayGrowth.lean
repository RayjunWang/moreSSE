import Paper.DelayPump

/-! # A bound on the first exponent with a prescribed property -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Delay
open Finset Matrix Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m n r k a b d j l : ℕ} {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m} {R : Matrix (Fin m) (Fin n) ℤ}


theorem earlier_power (u : n ≤ j)
    (e : B^(j+k) = B^(j+d+k)) : B^j = B^(j+d) := by
  have p : (1-(ints B)^d) * (ints B)^(j+k) = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,← pow_add,sub_eq_zero,← ints_pow,← ints_pow]
    rw [e,show d+(j+k) = j+d+k by omega]
  have q := clear_right p (n:=j) (by simpa using u)
  rw [Matrix.sub_mul,Matrix.one_mul,← pow_add,sub_eq_zero,Nat.add_comm d,← ints_pow,
    ← ints_pow] at q
  exact ints_inj q

theorem mass_strict {A : Mat n n} (u : ∀ i j, A i j ≤ B i j) (v : A ≠ B) : mass A < mass B := by
  obtain ⟨i,j,h⟩ : ∃ i j, A i j ≠ B i j := by
    by_contra! e
    exact v (Matrix.ext e)
  exact sum_lt_sum (fun x _ => sum_le_sum (fun y _ => u x y))
    ⟨i,mem_univ _,sum_lt_sum (fun y _ => u i y) ⟨j,mem_univ _,lt_of_le_of_ne (u i j) h⟩⟩

def Early (B : Mat n n) (a : ℕ) := ∀ b < a, B^b ≠ B^a

theorem Early.grows (h : Early B a) (u : n ≤ j) (v : j+d ≤ a) (p : 0 < d)
    (z : ∀ s, 0 < s → s ≤ n → s ∣ d) (k : ℕ) :
    mass (B^(j+k)) < mass (B^(j+d+k)) := by
  apply mass_strict
  · rw [Nat.add_right_comm j d k]
    exact monotone _ (by omega) z
  · intro e
    have t := earlier_power u e
    have t' := congrArg (fun X => X * B^(a-(j+d))) t
    simp only [← pow_add] at t'
    rw [show j+(a-(j+d)) = a-d by omega,show j+d+(a-(j+d)) = a by omega] at t'
    exact h _ (by omega) t'

theorem Early.count (h : Early B a) (p : 0 < d)
    (z : ∀ s, 0 < s → s ≤ n → s ∣ d)
    (u : n ≤ j) (v : j+d*b ≤ a) (k : ℕ) :
    b ≤ mass (B^(j+d*b+k)) := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at v ⊢
    exact Nat.lt_of_le_of_lt (ih (by omega)) (h.grows (by omega) v p z k)

theorem Early.bound (h : Early B a) (p : 0 < d)
    (z : ∀ s, 0 < s → s ≤ n → s ∣ d)
    (hB : mass (B^(a+k)) ≤ b) : a < n + d*(1+b) := by
  by_cases t : a < n
  · omega
  let q := (a-n)/d
  let i := n + (a-n)%d
  have e : i+d*q = a := by
    rw [show i+d*q = n + ((a-n)%d + d*((a-n)/d)) by unfold i q;omega,
      Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  have y := h.count p z (j:=i) (b:=q) (Nat.le_add_right _ _) e.le k
  rw [e] at y
  have m := Nat.mul_le_mul_left d (y.trans hB)
  have g := Nat.mod_lt (a-n) p
  rw [Nat.mul_add,Nat.mul_one]
  unfold i at e
  omega

end WilliamsSSE.Paper.Words.Delay
