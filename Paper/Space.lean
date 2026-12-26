import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Deterministic space and time

For fixed input, q states, two end markers, r work tapes and an alphabet
of b symbols, a run confined to s work squares on each tape has at most
q(n+2)(s b^s)^r different configurations. This implication does not
require any bound on the cost of generating a positive word.
-/
set_option autoImplicit false

namespace WilliamsSSE.Paper.Space

variable {α : Type*} {t : ℕ}

/-- A deterministic computation up to the first halting configuration.
The transition outside the work region is immaterial. -/
structure Stops (next : α → α) (halt : α → Prop) (a : ℕ → α) (t : ℕ) : Prop where
  step : ∀ i, i < t → a (i+1) = next (a i)
  first : ∀ i, i < t → ¬ halt (a i)
  last : halt (a t)

theorem Stops.unique {next : α → α} {halt : α → Prop} {a : ℕ → α}
    (h : Stops next halt a t) {i j : ℕ} (hi : i ≤ t) (hj : j ≤ t) (e : a i = a j) :
    i = j := by
  suffices v : ∀ m n, m < n → n ≤ t → a m = a n → False by
    rcases lt_trichotomy i j with r|r|r
    · exact False.elim (v i j r hj e)
    · exact r
    · exact False.elim (v j i r hi e.symm)
  intro m n r u e
  have d (k : ℕ) (hk : n+k ≤ t) : a (m+k) = a (n+k) := by
    induction k with
    | zero => exact e
    | succ k ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc,h.step _ (by omega),h.step _ (by omega),ih (by omega)]
  have q := d (t-n) (by omega)
  rw [Nat.add_sub_of_le u] at q
  exact h.first (m+(t-n)) (by omega) (q.symm ▸ h.last)

theorem Stops.bound [Fintype α] {next : α → α} {halt : α → Prop} {a : ℕ → α}
    (h : Stops next halt a t) : t < Fintype.card α := by
  have f : Function.Injective (fun i : Fin (t+1) => a i.val) :=
    fun i j e => Fin.ext (h.unique (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) e)
  have c := Fintype.card_le_of_injective _ f
  rwa [Fintype.card_fin] at c

abbrev Config (n q r b s : ℕ) :=
  Fin q × Fin (n+2) × (Fin r → Fin s × (Fin s → Fin b))

variable {n q r b s : ℕ}

theorem configuration_count :
    Fintype.card (Config n q r b s) = q * (n+2) * (s * b^s)^r := by
  simp [Config,mul_assoc]

theorem running_time {next : Config n q r b s → Config n q r b s}
    {halt : Config n q r b s → Prop} {a : ℕ → Config n q r b s}
    (h : Stops next halt a t) :
    t < q * (n+2) * (s * b^s)^r := configuration_count ▸ h.bound

theorem exponent : q * (n+2) * (s * b^s)^r ≤ 2^(q+(n+2)+(s+b*s)*r) := by
  rw [pow_add,pow_add,pow_mul,pow_add _ s,pow_mul]
  have h (i : ℕ) : i ≤ 2^i := (Nat.lt_two_pow_self).le
  exact Nat.mul_le_mul (Nat.mul_le_mul (h _) (h _))
    (Nat.pow_le_pow_left (Nat.mul_le_mul (h _) (Nat.pow_le_pow_left (h _) _)) _)

open Polynomial

noncomputable def exponentPolynomial (q r b : ℕ) (p : ℕ[X]) : ℕ[X] :=
  C q + (X + C 2) + (p + C b * p) * C r

theorem polynomial_space_time (p : ℕ[X]) {next : Config n q r b s → Config n q r b s}
    {halt : Config n q r b s → Prop} {a : ℕ → Config n q r b s}
    (h : Stops next halt a t) (hs : s ≤ p.eval n) :
    t < 2 ^ ((exponentPolynomial q r b p).eval n) := by
  apply (running_time h).trans_le
  apply exponent.trans
  simp only [exponentPolynomial,eval_add,eval_mul,eval_X,eval_C]
  gcongr
  all_goals omega

end WilliamsSSE.Paper.Space
