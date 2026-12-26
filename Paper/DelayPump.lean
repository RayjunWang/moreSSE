import Paper.WordDecisions

/-! # Adding a common multiple of cycle lengths -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Delay
open Finset Matrix Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m n r k a b d j l : ℕ} {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m} {R : Matrix (Fin m) (Fin n) ℤ}


def Falls (B : Mat n n) (d : ℕ) (i j : Fin n) (q : ℕ) :=
  (B^(q+d)) i j < (B^q) i j

variable {i v : Fin n}

theorem Falls.next (h : Falls B d i v (k+1)) :
    ∃ u, 0 < B i u ∧ Falls B d u v k := by
  by_contra! e
  apply h.not_ge
  rw [Nat.add_right_comm k 1 d,pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
  apply sum_le_sum
  intro u _
  by_cases q : B i u = 0
  · rw [q,zero_mul,zero_mul]
  exact Nat.mul_le_mul_left _ (not_lt.mp (e u (Nat.pos_of_ne_zero q)))

theorem Falls.path (h : Falls B d i v k) :
    ∃ x : ℕ → Fin n, x 0 = i ∧ (∀ a ≤ k, Falls B d (x a) v (k-a)) ∧
      ∀ a < k, 0 < B (x a) (x (a+1)) := by
  induction k generalizing i with
  | zero =>
    refine ⟨fun _ => i,rfl,fun a ha => ?_,by simp⟩
    simpa using h
  | succ k ih =>
    obtain ⟨u,f,g⟩ := h.next
    obtain ⟨x,p,q,t⟩ := ih g
    refine ⟨fun r => Nat.casesOn r i x,rfl,?_,?_⟩
    · rintro (_|a) z
      · exact h
      · simpa using q a (Nat.le_of_succ_le_succ z)
    · rintro (_|a) z
      · simpa [p] using f
      · exact t _ (Nat.lt_of_succ_lt_succ z)

theorem segment {x : ℕ → Fin n} (h : ∀ a < k, 0 < B (x a) (x (a+1)))
    (a b : ℕ) (u : a+b ≤ k) : 0 < (B^b) (x a) (x (a+b)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ]
    exact pos_mul.mpr ⟨_,ih (by omega),h _ u⟩

theorem repeat_cycle (h : 0 < (B^a) i i) (p : a ∣ d) : 0 < (B^d) i i := by
  obtain ⟨b,rfl⟩ := p
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,pow_add]
    exact pos_mul.mpr ⟨_,ih,h⟩

theorem Falls.no_cycle {q : ℕ} (h : Falls B d i v q) : (B^d) i i = 0 := by
  by_contra x
  apply h.not_ge
  rw [Nat.add_comm q,pow_add,Matrix.mul_apply]
  exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero x)).trans
    (single_le_sum (f:=fun j => (B^d) i j * (B^q) j v) (fun _ _ => Nat.zero_le _)
      (mem_univ i))

theorem monotone (B : Mat n n) (h : n ≤ k)
    (z : ∀ s, 0 < s → s ≤ n → s ∣ d) (i j : Fin n) :
    (B^k) i j ≤ (B^(k+d)) i j := by
  by_contra! q
  obtain ⟨x,_,p,t⟩ := Falls.path q
  have u : Function.Injective (fun a : Fin (n+1) => x a.val) := by
    have strict (a b : ℕ) (e : a < b) (l : b ≤ n) : x a ≠ x b := by
      intro s
      have w := segment t a (b-a) (by omega)
      rw [Nat.add_sub_of_le e.le,← s] at w
      have y := repeat_cycle w (z (b-a) (by omega) (by omega))
      rw [(p a (by omega)).no_cycle] at y
      omega
    intro a b e
    rcases lt_trichotomy a.val b.val with l|l|l
    · exact (strict _ _ l (Nat.le_of_lt_succ b.isLt) e).elim
    · exact Fin.ext l
    exact (strict _ _ l (Nat.le_of_lt_succ a.isLt) e.symm).elim
  have a := Fintype.card_le_of_injective _ u
  simp at a

end WilliamsSSE.Paper.Words.Delay
