import Paper.FactorToll
import Paper.DilationUnit
import Paper.RenewalSharp

/-! # A scalar family with a prescribed interval of returns -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

def span (N : ℕ) := 6*N-1
def width (N : ℕ) := 6*N-N
def limit (N : ℕ) := 2^bits N + 1
def piece (N : ℕ) := N.factorial^2*limit N
def rate (N : ℕ) := width N*(3*piece N)
def chunk (N i : ℕ) := if N < i then piece N * rate N ^ (i-1) else 0
def weight (N i : ℕ) := 3*chunk N i

def seed (N : ℕ) := Renewal.seriesOf (chunk N) (span N)
def basePoly (N : ℕ) := 1-Renewal.seriesOf (weight N) (span N)
def baseGraph (N : ℕ) := Renewal.graph (span N) (weight N)

theorem order (hn : 0 < N) : span N + 1 = 6*N := by unfold span; omega

theorem piece_pos (N : ℕ) : 0 < piece N := by
  unfold piece limit
  have := Nat.factorial_pos N
  positivity

theorem rate_pos (hn : 0 < N) : 0 < rate N := by
  have := piece_pos N
  have : 0 < width N := by unfold width; omega
  unfold rate
  positivity

theorem chunk_large (hn : 0 < N) (lt : N < i) : limit N ≤ chunk N i := by
  rw [chunk,if_pos lt]
  apply le_trans (b:=piece N)
  · exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _)
  exact Nat.le_mul_of_pos_right _ (pow_pos (rate_pos hn) _)

theorem band (hn : 0 < N) : Renewal.Band (N+1) (span N) (weight N) := by
  refine ⟨by omega,by unfold span;omega,?_,?_⟩
  · intro i h
    simp [weight,chunk,show ¬ N < i by omega]
  intro i h _
  have z := chunk_large hn h
  have : 0 < chunk N i := lt_of_lt_of_le (Nat.succ_pos _) z
  unfold weight
  omega

theorem scaled_series (d : ℕ) (r : ℕ → ℕ) (m : ℕ) :
    Renewal.seriesOf (fun i => d*r i) m = (d:Z)*Renewal.seriesOf r m := by
  rw [Renewal.seriesOf,Renewal.seriesOf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_assoc]

theorem identity (N : ℕ) : basePoly N = 1-3*seed N := by
  unfold basePoly seed weight
  rw [scaled_series]
  norm_num

theorem constant (N : ℕ) : (basePoly N).coeff 0 = 1 := by
  simp [basePoly,Renewal.series_constant]

theorem normal (N : ℕ) :
    Model (turn (ints (baseGraph N))) (Renewal.names (span N) (basePoly N)) :=
  Renewal.realization rfl

end WilliamsSSE.Paper.Factorial
end
