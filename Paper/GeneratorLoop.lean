import Paper.GeneratorHalt

/-! # Iteration that carries the pair of successive lists forward -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}

/-- The stopping time occurs only in the proof of termination. -/
def loop (w : I → ℤ) (S : Finset (I → ℕ)) (n : ℕ) (T V : Finset (I → ℕ))
    (e : (T,V) = round w S n) (b : n ≤ Nat.find (halt w S)) : Finset (I → ℕ) :=
  let U := pass w T V
  if h : U = V then V else
    have l : n < Nat.find (halt w S) := by
      apply lt_of_le_of_ne b
      intro g
      have a : pass w T V = V := by
        change (fun r : Finset (I → ℕ) × Finset (I → ℕ) => pass w r.1 r.2) (T,V) = (T,V).2
        rw [e,g]
        exact Nat.find_spec (halt w S)
      exact h a
    have f : (V,U) = round w S (n+1) := by
      exact congrArg (fun r => (r.2,pass w r.1 r.2)) e
    loop w S (n+1) V U f l
termination_by Nat.find (halt w S) - n

def complete (w : I → ℤ) (S : Finset (I → ℕ)) :=
  loop w S 0 ∅ S rfl (Nat.zero_le _)

theorem loop_eq (e : (T,V) = round w S n) (b : n ≤ Nat.find (halt w S)) :
    loop w S n T V e b = finish w S := by
  induction n, T, V, e, b using loop.induct w S with
  | case1 n T V e b U h =>
    rw [loop, dif_pos h]
    have eq : current w S (n+1) = current w S n := by
      rw [current_succ,current,← e]
      exact h
    have a := le_antisymm b (Nat.find_min' (halt w S) eq)
    have g : V = current w S n := congrArg Prod.snd e
    rw [g,a]
    rfl
  | case2 n T V e b U h l f ih =>
    rw [loop, dif_neg h]
    exact ih

theorem complete_eq (w : I → ℤ) (S : Finset (I → ℕ)) : complete w S = finish w S :=
  loop_eq ..

end WilliamsSSE.Paper.Generators
end
