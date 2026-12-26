import Paper.ImageHeight
import Paper.TimeByLength

/-! # One polynomial for all dimensions and lags -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}


open Fast (matrixSize vectorSize)
open ShortLag (digits)

theorem input_small (M : Z m n) : Small (matrixSize M) M := by
  intro i j
  have h : digits (M i j).natAbs ≤ vectorSize (M i) :=
    Finset.single_le_sum (f:=fun r => digits (M i r).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have b : vectorSize (M i) ≤ matrixSize M :=
    Finset.single_le_sum (f:=fun r => vectorSize (M r)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  exact (Machine.Binary.fits _).le.trans (Nat.pow_le_pow_right (by decide) (h.trans b))

def measure (F : Z m m) (G : Z n n) (X : Z m n) (l : ℕ) :=
  m+n+matrixSize F+matrixSize G+matrixSize X+l

theorem word_polynomial : ∃ P : Polynomial ℕ, ∀ d, wordBits d d d d d d ≤ P.eval d := by
  have t := Fast.Tiny.index (n:=id (α:=ℕ))
  have e : Fast.Tiny id (fun x : ℕ => wordBits x x x x x x) := by
    unfold wordBits ladderBits imageBits stepBits coordBits frameBits Pivot.inverseBits
    repeat' first | exact t | apply Fast.Tiny.add | apply Fast.Tiny.mul
  exact e

theorem word_dominates {u : ℕ} (r : m ≤ u) (s : n ≤ u) (a' : a ≤ u)
    (b' : b ≤ u) (t' : t ≤ u) (l' : l ≤ u) :
    wordBits m n a b t l ≤ wordBits u u u u u u := by
  unfold wordBits ladderBits imageBits stepBits coordBits frameBits Pivot.inverseBits
  gcongr

end WilliamsSSE.Paper.ImageBasis
end
