import Paper.CollectEffective

/-! # Reading roots, reversing a word and removing the constant part -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Polynomial

abbrev Token := ℕ × ℕ × Terms
abbrev Script := List Token

def letter (i j : ℕ) (a : Terms) : Script := [(i,j,a)]
def run (N : ℕ) : Script → St (RingAt N)
  | [] => 1
  | (i,j,a)::w => root i j (value N a) * run N w

def star (w : Script) : Script :=
  w.reverse.map fun t => (t.1,t.2.1,minus t.2.2)

def constant (v : Terms) : Terms :=
  (v.1.filter (fun i => decide (i = 0)), v.2.filter (fun i => decide (i = 0)))

def atZero (w : Script) : Script :=
  w.map fun t => (t.1,t.2.1,constant t.2.2)

def relative (w : Script) : Script := w ++ star (atZero w)

theorem run_letter (N i j : ℕ) (a : Terms) :
    run N (letter i j a) = root i j (value N a) := by
  simp [letter, run]

theorem run_append (N : ℕ) (w z : Script) :
    run N (w ++ z) = run N w * run N z := by
  induction w with
  | nil => simp [run]
  | cons t w h =>
    obtain ⟨i,j,a⟩ := t
    simp [run,h,mul_assoc]

theorem run_star (N : ℕ) (w : Script) : run N (star w) = (run N w)⁻¹ := by
  induction w with
  | nil => simp [star, run]
  | cons t w h =>
    obtain ⟨i,j,a⟩ := t
    have p : star ((i,j,a)::w) = star w ++ letter i j (minus a) := by
      simp [star,letter]
    rw [p,run_append,h,run_letter,minus_value,run,mul_inv_rev]
    by_cases e : i = j
    · subst i
      simp [diag]
    exact congrArg _ ((family (RingAt N)).neg e (value N a))

theorem constant_terms (N : ℕ) (v : List ℕ) :
    reduce N (terms (v.filter fun i => decide (i = 0))) =
      (Int.castRingHom (RingAt N)) (eval 0 (terms v)) := by
  induction v with
  | nil => simp [terms]
  | cons i v ih =>
    cases i with
    | zero => simp [terms,ih]
    | succ i => simp [terms,ih]

theorem constant_value {N : ℕ} (h : 0 < N) (a : Terms) :
    value N (constant a) =
      (Int.castRingHom (RingAt N)) (aug h (value N a)) := by
  simp only [value, aug_reduce, signed, constant, map_sub, constant_terms]

theorem run_atZero {N : ℕ} (h : 0 < N) (w : Script) :
    run N (atZero w) = push (Int.castRingHom (RingAt N)) (push (aug h) (run N w)) := by
  induction w with
  | nil => simp [atZero,run]
  | cons t w ih =>
    obtain ⟨i,j,a⟩ := t
    change run N ((i,j,constant a)::atZero w) = _
    rw [run,ih,constant_value h,run,map_mul,map_mul,push_root,push_root]

theorem run_relative {N : ℕ} (h : 0 < N) (w : Script) :
    run N (relative w) = strip (aug h) (run N w) := by
  rw [relative, run_append, run_star, run_atZero h, strip]

theorem valid_relative {N : ℕ} (h : 0 < N) {w : Script} (p : project (run N w) = 1) :
    Relative (aug h) (run N (relative w)) := by
  rw [run_relative h]
  exact strip_relative (aug h) p

end WilliamsSSE.Paper.CentralWord
end
