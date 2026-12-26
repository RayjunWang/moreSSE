import Paper.RegisterFirst

/-! # Reading a valuation by bounded power tests -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset MinorWeights
variable {d m p e : X → ℕ} {z : X → ℤ}

theorem exponent_lt {p a : ℕ} (v : 0<a) (u : p.Prime) :
    a.factorization p < levels a := by
  have e := Nat.le_of_dvd v (Nat.ordProj_dvd a p)
  have h : 2^a.factorization p ≤ a := (Nat.pow_le_pow_left u.two_le _).trans e
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (h.trans_lt (level_low a))

theorem Can.valuation (v : Can Γ p) (r : Read Γ m)
    (u : ∀ x, (p x).Prime) (z : ∀ x, m x ≠ 0) :
    Can Γ (fun x => (m x).factorization (p x)) := by
  refine r.levels.cut (fun x => (exponent_lt (Nat.pos_of_ne_zero (z x)) (u x)).le) ?_
  intro Y Δ w i t _
  exact (((v.read.pull w).pow t).dvd (r.pull w)).congr
    fun y => (u (w y)).pow_dvd_iff_le_factorization (z _)

theorem Can.complementary (v : Can Γ p) (r : Read Γ m)
    (u : ∀ x, (p x).Prime) (z : ∀ x, m x ≠ 0) :
    Read Γ (fun x => other (m x) (p x)) :=
  r.div (v.read.pow (v.valuation r u z))

theorem Can.clog (p : Can Γ a) (u : ∀ x, 0<a x) :
    Can Γ (fun x => Nat.clog 2 (a x)) :=
  (p.sub (.lit 1)).levels.congr fun x => congrArg (Nat.clog 2) (Nat.sub_add_cancel (u x))

theorem Can.clog_bound (p : Can Γ a) (u : ∀ x, 0<a x) :
    Small Γ.size (fun x => 2^Nat.clog 2 (a x)) := by
  apply (p.sub (.lit 1)).upper.bound.mono
  intro x
  unfold Machine.levels
  rw [Nat.sub_add_cancel (u x)]

end WilliamsSSE.Paper.Machine
end
