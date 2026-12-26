import Paper.GeneratorCovered

/-! # Termination by the finite-dimensional well-quasi-order -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}

theorem increasing (w : I → ℤ) (S : Finset (I → ℕ)) : Monotone (current w S) :=
  monotone_nat_of_le_succ (fun _ => keep ..)

theorem once (w : I → ℤ) (S : Finset (I → ℕ)) (p : n < k) :
    Disjoint (pending (round w S n).1 (current w S n))
      (pending (round w S k).1 (current w S k)) := by
  cases k with
  | zero => omega
  | succ k =>
    have e : current w S n ⊆ current w S k := increasing w S (by omega)
    apply disjoint_left.mpr
    intro a h g
    obtain ⟨b,d⟩ := mem_product.mp (mem_sdiff.mp h).1
    exact (mem_sdiff.mp g).2 (mem_product.mpr ⟨e b,e d⟩)

theorem halt (w : I → ℤ) (S : Finset (I → ℕ)) :
    ∃ n, current w S (n+1) = current w S n := by
  by_contra h
  have u (n : ℕ) : ∃ z ∈ current w S (n+1), z ∉ current w S n := by
    by_contra! q
    exact h ⟨n,Subset.antisymm (fun _ hz => q _ hz) (increasing w S (Nat.le_succ _))⟩
  choose z a b using u
  obtain ⟨i,j,v,c⟩ := comparable w z
  have d : z i ∈ current w S j := increasing w S v (a i)
  exact fresh (a j) (b j) d c

def finish (w : I → ℤ) (S : Finset (I → ℕ)) :=
  current w S (Nat.find (halt w S))

theorem result (w : I → ℤ) (S : Finset (I → ℕ)) :
    S ⊆ finish w S ∧ Handled w (finish w S) (finish w S) := by
  let n := Nat.find (halt w S)
  have h : Handled w (current w S n) (current w S (n+1)) := (seen w S n).advance
  rw [Nat.find_spec (halt w S)] at h
  exact ⟨increasing w S (Nat.zero_le n),h⟩

end WilliamsSSE.Paper.Generators
end
