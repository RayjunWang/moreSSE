import Paper.CollectPolynomial

/-! # Surjectivity and the finite coefficient test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Polynomial

theorem nat_constant (n : ℕ) : ∃ c, signed c = C (n:ℤ) := by
  induction n with
  | zero => exact ⟨nilTerms, by simp [signed_nil]⟩
  | succ n ih =>
    obtain ⟨a, h⟩ := ih
    exact ⟨plus a (power 0), by simp [signed_plus, h, signed_power]⟩

theorem int_constant (z : ℤ) : ∃ c, signed c = C z := by
  obtain ⟨a, h⟩ := nat_constant z.natAbs
  by_cases hz : 0 ≤ z
  · exact ⟨a, h.trans (congrArg C (by omega))⟩
  refine ⟨minus a, ?_⟩
  rw [signed_minus, h, ← map_neg, show -(z.natAbs:ℤ) = z by omega]

theorem represent (p : Polynomial ℤ) : ∃ a, signed a = p := by
  induction p using Polynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨plus a b, signed_plus a b⟩
  | monomial n a =>
    obtain ⟨c, h⟩ := int_constant a
    exact ⟨times c (power n), by rw [signed_times, h, signed_power, C_mul_X_pow_eq_monomial]⟩

theorem onto (N : ℕ) (r : RingAt N) : ∃ a, value N a = r := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨a, ha⟩ := represent f
  refine ⟨a, ?_⟩
  rw [value, ha]
  rfl

def tally (i : ℕ) (a : List ℕ) : ℕ :=
  a.foldr (fun n k => if n = i then k+1 else k) 0

theorem terms_at (i : ℕ) (a : List ℕ) : (terms a).coeff i = (tally i a : ℤ) := by
  induction a with
  | nil => simp [terms, tally]
  | cons j a ih =>
    change (X^j + terms a).coeff i = ((if j=i then tally i a+1 else tally i a : ℕ) : ℤ)
    rw [coeff_add, ih, coeff_X_pow]
    by_cases e : j = i
    · subst j
      simp [add_comm]
    simp [e, Ne.symm e]

def sameAt (a b : Terms) (i : ℕ) : Prop :=
  tally i a.1 + tally i b.2 = tally i b.1 + tally i a.2

def same (N : ℕ) (a b : Terms) : Prop := ∀ i < N, sameAt a b i

theorem value_eq (N : ℕ) (a b : Terms) : value N a = value N b ↔ same N a b := by
  rw [value, value, ← sub_eq_zero, ← map_sub]
  change Ideal.Quotient.mk (modulus N) _ = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, modulus, Ideal.mem_span_singleton, X_pow_dvd_iff]
  unfold same sameAt signed
  simp only [coeff_sub, terms_at]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  omega

end WilliamsSSE.Paper.CentralWord
end
