import SSE

/-! # Finite signed lists of powers in a truncated polynomial ring -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Polynomial

/-- A polynomial code consists of the exponents of its positive and
negative terms. Repetitions are allowed. -/
abbrev Terms := List ℕ × List ℕ

def plus (a b : Terms) : Terms := (a.1 ++ b.1, a.2 ++ b.2)
def minus (a : Terms) : Terms := (a.2, a.1)
def cross (a b : List ℕ) := a.flatMap fun i => b.map fun j => i+j
def times (a b : Terms) : Terms :=
  (cross a.1 b.1 ++ cross a.2 b.2, cross a.1 b.2 ++ cross a.2 b.1)
def nilTerms : Terms := ([], [])
def power (i : ℕ) : Terms := ([i], [])

def terms : List ℕ → Polynomial ℤ
  | [] => 0
  | i::t => X^i + terms t

def signed (a : Terms) := terms a.1 - terms a.2
def value (N : ℕ) (a : Terms) := reduce N (signed a)

theorem join_terms (a b : List ℕ) : terms (a ++ b) = terms a + terms b := by
  induction a with
  | nil => simp [terms]
  | cons i t ih => simp [terms, ih, add_assoc]

theorem shift_terms (i : ℕ) (a : List ℕ) :
    terms (a.map fun j => i+j) = X^i * terms a := by
  induction a with
  | nil => simp [terms]
  | cons j t ih => simp [terms, ih, pow_add, mul_add]

theorem convolve (a b : List ℕ) : terms (cross a b) = terms a * terms b := by
  induction a with
  | nil => simp [cross, terms]
  | cons i t ih =>
    change terms (b.map (fun j => i+j) ++ cross t b) = _
    rw [join_terms, shift_terms, ih, terms, add_mul]

theorem signed_plus (a b : Terms) : signed (plus a b) = signed a + signed b := by
  simp only [signed, plus, join_terms]
  ring

theorem signed_minus (a : Terms) : signed (minus a) = -signed a := by
  simp [signed, minus]

theorem signed_times (a b : Terms) : signed (times a b) = signed a * signed b := by
  simp only [signed, times, join_terms, convolve]
  ring

theorem signed_power (i : ℕ) : signed (power i) = X^i := by
  simp [signed, power, terms]

theorem signed_nil : signed nilTerms = 0 := by
  simp [signed, nilTerms, terms]

theorem plus_value (N : ℕ) (a b : Terms) : value N (plus a b) = value N a + value N b := by
  rw [value, signed_plus, map_add]
  rfl

theorem minus_value (N : ℕ) (a : Terms) : value N (minus a) = -value N a := by
  rw [value, signed_minus, map_neg]
  rfl

theorem times_value (N : ℕ) (a b : Terms) : value N (times a b) = value N a * value N b := by
  rw [value, signed_times, map_mul]
  rfl

theorem power_value (N i : ℕ) : value N (power i) = tau N ^ i := by
  rw [value, signed_power, map_pow]
  rfl

theorem nil_value (N : ℕ) : value N nilTerms = 0 := by
  rw [value, signed_nil, map_zero]

end WilliamsSSE.Paper.CentralWord
end
