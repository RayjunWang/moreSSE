import Paper.TimeHalving

/-! # Eliminating entries to the right of the current pivot -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Matrix Finset
namespace ColumnBasis
variable {r m l k t j D : ℕ}
variable {C : Wide r m} {B : Pivot.Z r m} {p : Fin r} {v : Fin (r+m)}

def turnTo (D : ℕ) (C : Wide r m) (p : Fin r) (j : Fin (r+m)) :=
  if p.val < j.val then clear D C p j D.size else C

def row (D : ℕ) (C : Wide r m) (p : Fin r) : ℕ → Wide r m
  | 0 => C
  | k+1 => if h : k<r+m then turnTo D (row D C p k) p ⟨k,h⟩ else row D C p k

def Cleared (C : Wide r m) (p : Fin r) (k : ℕ) :=
  ∀ j : Fin (r+m), p.val < j.val → j.val < k → C p j = 0

theorem row_ok (s : Live D p C) (e : k ≤ r+m) :
    Live D p (row D C p k) ∧ lattice (row D C p k) = lattice C ∧
      Cleared (row D C p k) p k := by
  induction k with
  | zero => exact ⟨s,rfl,fun _ _ u => (Nat.not_lt_zero _ u).elim⟩
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    rw [row.eq_2,dif_pos (show k<r+m from e),turnTo]
    let j : Fin (r+m) := ⟨k,e⟩
    split
    next h =>
      have q : p.val < j.val := h
      refine ⟨a.clear q _,(clear_span a q _).trans b,?_⟩
      intro i t r
      by_cases w : i=j
      · subst i;exact clear_zero a q
      rw [clear_other D _ t w]
      exact c i t (by have : i.val ≠ k := fun z => w (Fin.ext z);omega)
    next h =>
      have : ¬ p.val < k := h
      exact ⟨a,b,fun i t r => c i t (by omega)⟩

theorem next_row (s : Ready D p.val C) (d : 0<D) :
    Ready D (p.val+1) (row D C p (r+m)) ∧ lattice (row D C p (r+m)) = lattice C := by
  obtain ⟨b,e,t⟩ := row_ok (s.live d) le_rfl
  refine ⟨⟨b.box,⟨?_,?_⟩,b.keep⟩,e⟩
  · intro i a
    by_cases h : i=p
    · subst i;exact b.pos
    exact b.done.pos _ (by omega)
  intro i j a w
  by_cases h : i=p
  · subst i;exact t j w j.isLt
  exact b.done.zero i j (by omega) w

end ColumnBasis

end WilliamsSSE.Paper.Fast
end
