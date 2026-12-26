import Paper.CollectCode
import Paper.CyclicExpansion

/-! # A root word for every signed generator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer

theorem run_onto (N : ℕ) (z : St (RingAt N)) : ∃ w, run N w = z := by
  obtain ⟨T,h⟩ := Stable.word z
  induction h with
  | one => exact ⟨[],rfl⟩
  | @root i j _ a =>
    obtain ⟨u,rfl⟩ := onto N a
    exact ⟨letter i j u,run_letter N i j _⟩
  | mul _ _ ih jh =>
    obtain ⟨u,rfl⟩ := ih
    obtain ⟨v,rfl⟩ := jh
    exact ⟨u ++ v, run_append N u v⟩

def geo (v : Terms) : ℕ → Terms
  | 0 => nilTerms
  | n+1 => plus (power 0) (times v (geo v n))

theorem geo_value (N : ℕ) (a : Terms) (n : ℕ) :
    value N (geo a n) = geometric (value N a) n := by
  induction n with
  | zero => exact nil_value N
  | succ n ih => rw [geo,plus_value,power_value,pow_zero,times_value,ih,geometric]

def reflected (a b : Terms) :=
  (letter 0 1 a ++ letter 1 0 (minus b)) ++ letter 0 1 a

def torus (a b : Terms) :=
  reflected a b ++ reflected (minus (power 0)) (minus (power 0))

def symbol (a b r : Terms) :=
  (((letter 1 0 (minus (times b r)) ++ letter 0 1 (minus a)) ++ letter 1 0 b) ++
    letter 0 1 (times a r)) ++ star (torus (plus (power 0) (minus (times a b))) r)

theorem reflected_value (N : ℕ) (a b : Terms) :
    run N (reflected a b) = Layer.swap 0 1 (value N a) (value N b) := by
  simp only [reflected,run_append,run_letter,minus_value,Layer.swap]

theorem torus_value (N : ℕ) (a b : Terms) :
    run N (torus a b) = Symbols.diagonal (value N a) (value N b) := by
  rw [torus,run_append,reflected_value,reflected_value,minus_value,power_value,pow_zero]
  rfl

theorem symbol_value (N : ℕ) (a b r : Terms) :
    run N (symbol a b r) = Symbols.ds (value N a) (value N b) (value N r) := by
  simp only [symbol,run_append,run_star,torus_value,run_letter,plus_value,minus_value,
    power_value,pow_zero,times_value,Symbols.ds,sub_eq_add_neg]

def slot (N i : ℕ) : Script :=
  if i = 0 then []
  else symbol (power i) (power 1) (geo (times (power 1) (power i)) N)

theorem slot_value {N : ℕ} (h : 0 < N) (i : ℕ) :
    run N (slot N i) = (Layers.encode h (Cycles.generator N (i+1))).val := by
  by_cases e : i = 0
  · subst i
    rw [slot,if_pos rfl, Cycles.one,Layers.encode_zero]
    rfl
  rw [slot,if_neg e,symbol_value,geo_value,times_value,power_value,power_value,pow_one]
  exact (Cycles.in_symbols h i (Nat.pos_of_ne_zero e)).symm

end WilliamsSSE.Paper.CentralWord
end
