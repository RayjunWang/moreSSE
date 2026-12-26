import Paper.ForbiddenRow

/-! # Entry estimates counting the monomials of the commutator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}
open Matrix
local notation "I" => Fin 3
local notation "M" => Matrix I I S
local notation "PM" => Matrix I I P
local notation "G" => (Matrix I I S)ˣ
local notation "W" => I → S
local notation "V" => I → ℝ
local notation "N" => (2*k)

structure Entry (k : ℕ) (c : ℝ) (p : P) : Prop where
  integer : Whole p
  early : Deep (2*k) (p:S)
  late : Ends (4*(2*k)) p
  bound : Fits p (c*(3*r^(2*k)))

theorem Entry.zero (k : ℕ) : Entry k 0 0 := by
  exact ⟨Whole.zero,by rw [Polynomial.coe_zero]; exact Deep.zero _,
    Ends.zero _,Fits.zero (by rw [zero_mul])⟩

theorem Entry.neg {c : ℝ} (e : Entry k c p) : Entry k c (-p) :=
  ⟨e.integer.neg,by rw [Polynomial.coe_neg]; exact e.early.neg,e.late.neg,e.bound.neg⟩

theorem Entry.two (e : Entry k 1 p) (f : Entry k 1 q) : Entry k 2 (p+q) := by
  refine ⟨e.integer.add f.integer,?_,e.late.add f.late,?_⟩
  · rw [Polynomial.coe_add]
    exact e.early.add f.early
  · exact (e.bound.add f.bound).relax (by linarith)

theorem Entry.mono (g : Data k) (l : N ≤ m) (t : m < 4*N) :
    Entry k 1 (X^m) := by
  refine ⟨Whole.power _,?_,Ends.power t,?_⟩
  · rw [Polynomial.coe_pow,Polynomial.coe_X]
    exact (Deep.xpow _).mono l
  · rw [one_mul]
    exact (Fits.power _).relax ((pow_le_pow_of_le_one Rp.le Rlt.le l).trans g.pow)

theorem entries (g : Data k) (i j : I) : Entry k (counts i j) ((U k-1) i j) := by
  have h := g.pos
  have a := Entry.mono g (show 2*k ≤ 2*k by omega) (by omega)
  have c := Entry.mono g (show 2*k ≤ 3*k by omega) (by omega)
  have e := Entry.mono g (show 2*k ≤ 4*k by omega) (by omega)
  rw [dev]
  fin_cases i <;> fin_cases j
  · exact a.two e
  · exact c
  · exact Entry.zero _
  · exact c.neg
  · exact a.neg
  all_goals exact Entry.zero _

theorem integers (g : Data k) (i j : I) : Whole (U k i j) := by
  have h : Whole ((1:PM) i j) := by
    rw [Matrix.one_apply]
    split
    · exact Whole.one
    · exact Whole.zero
  have e := (entries g i j).integer.add h
  rwa [Matrix.sub_apply,sub_add_cancel] at e

end WilliamsSSE.Paper.Forbidden
end
