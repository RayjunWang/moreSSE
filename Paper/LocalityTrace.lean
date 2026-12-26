import Paper.LocalityDiagonal

/-! # Generating trace-zero matrices in the square-zero layer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence Williams.Congruence.Slots
variable {e : I ↪ ℕ} {U V W : Matrix I I Z}
variable {F G : Matrix I I (Jet (N+1))} {x : Jet (N+1)}

theorem trace_zero (p : Thick F) (a : F.trace = 0) : Available F := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    rw [show F = 0 by ext i; exact isEmptyElim i]
    exact .zero
  | inr h =>
    obtain ⟨z⟩ := h
    let e : Jet (N+1) →+ Matrix I I (Jet (N+1)) := Matrix.singleAddMonoidHom z z
    let g (i j : I) := Matrix.single i j (F i j) + (if i=j then e (-(F i i)) else 0)
    have q (i j : I) : Available (g i j) := by
      unfold g
      split
      · subst j
        exact diagonal_pair i z (p i i)
      · rename_i t
        rw [add_zero]
        exact off t (p i j)
    have t : Available (∑ i, ∑ j, g i j) :=
      .sum fun i _ => .sum fun j _ => q i j
    have u : (∑ i, F i i) = 0 := a
    simp only [g,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      ← map_sum,Finset.sum_neg_distrib,u,neg_zero,map_zero,add_zero] at t
    rw [← Matrix.matrix_eq_sum_single F] at t
    exact t

end WilliamsSSE.Paper.Locality
end
