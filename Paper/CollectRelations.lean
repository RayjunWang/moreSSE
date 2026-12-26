import Paper.CollectCode

/-! # A finite list of instances of the defining relations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation

open scoped Classical

abbrev Claim := Script × Script
abbrev Request := Script × Token × Token

def guard (p : Prop) [Decidable p] (u v : Script) : Claim :=
  if p then (u,v) else ([],[])

/-- All the entries are judgments of equality. False side conditions
give an empty reflexive pair. This makes the list length constant. -/
def inputs (N : ℕ) (w : Script) (i j k l : ℕ) (a b : Terms) : List Claim :=
  [(w,w), (letter i i a, []), (letter i j nilTerms, []),
   guard (same N a b) (letter i j a) (letter i j b),
   guard (i ≠ j) (letter i j (plus a b)) (letter i j a ++ letter i j b),
   guard (i ≠ j ∧ k ≠ l ∧ i ≠ l ∧ j ≠ k)
     (letter i j a ++ letter k l b) (letter k l b ++ letter i j a),
   guard (i ≠ j ∧ j ≠ k ∧ i ≠ k) (letter i j a ++ letter j k b)
     (letter i k (times a b) ++ (letter j k b ++ letter i j a))]

def initial (N : ℕ) (v : Request) :=
  inputs N v.1 v.2.1.1 v.2.1.2.1 v.2.2.1 v.2.2.2.1 v.2.1.2.2 v.2.2.2.2

def trueClaim (N : ℕ) (c : Claim) := run N c.1 = run N c.2

variable {N : ℕ} {u v : Script}

theorem true_guard {p : Prop} [Decidable p] (e : p → run N u = run N v) :
    trueClaim N (guard p u v) := by
  unfold guard
  split
  · exact e ‹p›
  rfl

theorem true_inputs (N : ℕ) (w : Script) (i j k l : ℕ) (a b : Terms) :
    ∀ c ∈ inputs N w i j k l a b, trueClaim N c := by
  let g := family (RingAt N)
  simp only [inputs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨rfl, ?_, ?_, true_guard ?_, true_guard ?_, true_guard ?_, true_guard ?_⟩
  · change run N (letter i i a) = 1
    rw [run_letter, diag]
  · change run N (letter i j nilTerms) = 1
    rw [run_letter, nil_value]
    by_cases e : i = j
    · subst j
      exact diag _ _
    exact g.zero e
  · intro e
    rw [run_letter, run_letter, (value_eq N a b).mpr e]
  · intro h
    rw [run_append,run_letter,run_letter,run_letter,plus_value]
    exact g.add h _ _
  · rintro ⟨ij,kl,il,jk⟩
    simp only [run_append,run_letter]
    exact (g.apart ij kl il jk _ _).eq
  rintro ⟨ij,jk,ik⟩
  simp only [run_append,run_letter,times_value]
  exact g.chain ij jk ik _ _

end WilliamsSSE.Paper.CentralWord
end
