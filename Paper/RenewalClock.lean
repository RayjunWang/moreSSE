import Paper.RenewalGap

/-! # A succession of short returns with one marked final return -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Renewal
open Williams Williams.Components Signed Periods Finset Matrix
variable {h m d k s : ℕ} {p : ℕ → ℕ}

def age (h s i : ℕ) := if i < s then i%h else i-s

structure Split (d h m s : ℕ) : Prop where
  positive : 0 < h
  low : s+h ≤ d
  high : d ≤ s+(m+1)
  boundary : h ∣ s

theorem split (b : Band h m p) (e : h ≤ d) : ∃ s, Split d h m s := by
  refine ⟨d-h-d%h,b.pos,by omega,?_,?_⟩
  · have := Nat.mod_lt d b.pos
    have := b.wide
    omega
  · have q := Nat.mod_add_div d h
    rw [show d-h-d%h = h*(d/h)-h by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_refl _)

namespace Split
variable (w : Split d h m s)
include w

theorem bounded {i : ℕ} (v : i < d) : age h s i ≤ m := by
  have := w.high
  have := w.low
  have := Nat.mod_lt i w.positive
  unfold age
  split_ifs <;> omega

theorem young {i : ℕ} (a : i ≤ s) : age h s i = i%h := by
  rcases lt_or_eq_of_le a with u|rfl
  · rw [age,if_pos u]
  simp [age,Nat.mod_eq_zero_of_dvd w.boundary]

theorem next (i : ℕ) :
    age h s (i+1) = age h s i+1 ∨ age h s (i+1) = 0 ∧ age h s i+1 = h := by
  by_cases u : i < s
  · rw [w.young (show i+1 ≤ s from u),w.young u.le]
    rw [Nat.add_mod]
    have := Nat.mod_lt i w.positive
    by_cases a : h = 1
    · simp [a,Nat.mod_one]
    rw [Nat.mod_eq_of_lt (show 1 < h by omega)]
    rcases lt_or_eq_of_le (show i%h+1 ≤ h by omega) with l|e
    · exact .inl (Nat.mod_eq_of_lt l)
    · exact .inr ⟨by rw [e,Nat.mod_self],e⟩
  left
  rw [age,age,if_neg u,if_neg (by omega)]
  omega

theorem last {i : ℕ} (v : i+1 = d) : h ≤ age h s i+1 := by
  have := w.low
  have := w.positive
  rw [age,if_neg (by omega)]
  omega

end Split

end WilliamsSSE.Paper.Renewal
