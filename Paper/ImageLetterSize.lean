import Paper.ImageLetters

/-! # Bounding the true sizes of the two signed rectangular fields -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}

open Fast Fast.Route
open WilliamsSSE.Signed (Chain)
open ShortLag (digits)
open Machine.Binary
open Finset
variable {F : Z m m} {G : Z n n} {X : Z m n} {w : List Letter}

theorem row_width (p : Small b X) (i : Fin m) (j : Fin n) :
    digits (X i j).natAbs ≤ b+1 := by
  apply digit_bound _ (Nat.succ_pos b)
  rw [pow_succ]
  have : 0 < (2:ℕ)^b := by positivity
  exact (p i j).trans_lt (by omega)

theorem matrix_width (p : Small b X) (u : m ≤ d) (v : n ≤ d) :
    matrixSize X ≤ d*(d*(b+1)) := by
  have z (i : Fin m) : vectorSize (X i) ≤ n*(b+1) := by
    have e := sum_le_sum (s:=univ) fun j _ => row_width p i j
    simpa [vectorSize] using e
  have h : matrixSize X ≤ m*(n*(b+1)) := by
    have e := sum_le_sum (s:=univ) fun i _ => z i
    simpa [matrixSize] using e
  exact h.trans (Nat.mul_le_mul u (Nat.mul_le_mul_right _ v))

def oneSize (d b : ℕ) := d+d+d*(d*(b+1))+d*(d*(b+1))+2

theorem Path.written (p : Path d b F G X l) :
    ∃ w : List Letter, Written F G X w ∧ w.length = l ∧ ∀ s ∈ w, s.size ≤ oneSize d b := by
  induction p with
  | empty => exact ⟨[],.empty _,rfl,by simp⟩
  | single R S u v c e =>
    refine ⟨_,.step R S,rfl,?_⟩
    intro s h
    obtain rfl := List.mem_singleton.mp h
    have a := matrix_width c u v
    have t := matrix_width e v u
    simp only [oneSize,Letter.size]
    omega
  | join _ _ u v =>
    obtain ⟨x,a,c,j⟩ := u
    obtain ⟨y,e,f,i⟩ := v
    refine ⟨_,a.join e,by rw [List.length_append,c,f],?_⟩
    intro r b
    exact (List.mem_append.mp b).elim (j r) (i r)

end WilliamsSSE.Paper.ImageBasis
end
