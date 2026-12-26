import Paper.SmallExpansion
import Paper.SmallPrimitive

/-! # Rectangular return lists and a single split at their marked vertices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}

variable {R : Matrix I J ℕ} {B : ℕ → Matrix J I ℕ}

def from_left (R : Matrix I J ℕ) (w : Expansion B) :
    Expansion (fun n => R * B n) where
  R := w.R
  C := R * w.C
  B := w.B
  N := w.N
  nil := w.nil
  coeff n := by rw [w.coeff];simp only [Matrix.mul_assoc]

def from_right (R : Matrix I J ℕ) (w : Expansion B) :
    Expansion (fun n => B n * R) where
  R := w.R
  C := w.C
  B := w.B * R
  N := w.N
  nil := w.nil
  coeff n := by rw [w.coeff];simp only [Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq J] in
theorem split_sse (R : Matrix I J ℕ) (w : Expansion B) :
    Subdivision.SSE (from_left R w).graph (from_right R w).graph := by
  apply Subdivision.pair_of (fromBlocks R 0 0 (1 : Matrix w.R w.R ℕ))
    (fromBlocks (B 0) w.C w.B w.N)
  · rw [fromBlocks_multiply]
    simp [from_left,Expansion.graph]
  rw [fromBlocks_multiply]
  simp [from_right,Expansion.graph]

theorem split_list (w : ∀ n, m < n → B n = 0) (R : Matrix I J ℕ) :
    Subdivision.SSE (front m (fun n => R * B n)) (front m (fun n => B n * R)) := by
  obtain ⟨a⟩ := expand (V:=B) ⟨m+1,w⟩
  have l := relay (m:=m) (fun n e => by rw [w n e,Matrix.mul_zero]) (from_left R a)
  have r := relay (m:=m) (fun n e => by rw [w n e,Matrix.zero_mul]) (from_right R a)
  exact l.join ((split_sse R a).join r.rev)

def single (p : ℕ → ℕ) (n : ℕ) : Matrix Unit Unit ℕ := Matrix.of fun _ _ => p (n+1)

def once (m : ℕ) : Fin (m+1) ≃ Deck m Unit :=
  (Equiv.prodPUnit (Fin (m+1))).symm

theorem column (m : ℕ) (p : ℕ → ℕ) :
    (compact m (single p)).submatrix (once m) (once m) = Renewal.graph m p := by
  ext i j
  change compact m (single p) (i,()) (j,()) = _
  by_cases h : j = 0 <;> by_cases a : j.val=i.val+1 <;>
    simp [compact,Factorial.block,single,Renewal.graph,h,a]

theorem consecutive (m : ℕ) (p : ℕ → ℕ) :
    (front m (single p)).submatrix (once m) (once m) = scalar m p :=
  congrArg Matrix.transpose (column m p)

theorem single_sse (m : ℕ) (p : ℕ → ℕ) :
    Subdivision.SSE (front m (single p)) (scalar m p) := by
  rw [← consecutive]
  exact reorder _ _

end WilliamsSSE.Paper.SmallGraphs
end

