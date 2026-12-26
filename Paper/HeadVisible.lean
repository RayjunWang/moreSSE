import Paper.HeadLocal

/-! # Evaluating all gate tests from the symbol under the head -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

def stored (w : Bank k) : Work k := fun i => enc (w i)

theorem stored_inside {w : Bank k} (h : ∀ i, w i ≤ 2^n-1) :
    Inside (n+1) (stored w) := fun i => Nat.lt_succ_of_le (pos_le (h i))

theorem visible (w : Bank k) (i : Fin (k+1)) : view (stored w) i = tag (w i) :=
  enc_read _

def bit : Symbol → Bool
  | .blank => false
  | .bottom => true
  | .digit b => b

def more : Symbol → Bool
  | .digit _ => true
  | _ => false

def test (u : Symbol) : Peek → Bool
  | .nonempty => decide (u ≠ .blank)
  | .odd => bit u
  | .more => more u
  | .even => !(bit u)

theorem blank : tag x = .blank ↔ x = 0 := by
  simp [tag]; split_ifs <;> simp_all

theorem bit_tag (x : ℕ) : bit (tag x) = oddBit x := by
  by_cases h : x = 0
  · subst x; rfl
  by_cases g : x = 1
  · subst x; rfl
  rw [tag,if_neg h,if_neg g];rfl

theorem test_tag (x : ℕ) (e : Peek) : test (tag x) e = e.eval x := by
  cases e with
  | nonempty => simp [test,blank,Peek.eval]
  | odd => exact bit_tag x
  | more =>
    by_cases v : x = 0
    · subst x; rfl
    by_cases g : x = 1
    · subst x; rfl
    rw [test,tag,if_neg v,if_neg g,Peek.eval,decide_eq_true (by omega : 1 < x)];rfl
  | even =>
    rw [test,bit_tag,oddBit,Peek.eval]
    by_cases h : x%2 = 0
    · simp [h]
    simp [show x%2 = 1 by omega]

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
