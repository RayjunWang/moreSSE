import Paper.FactorBase

/-! # Pulling the scalar polynomial back through a common multiple -/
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

open _root_.WilliamsSSE.Paper.Dilation

def smaller (N : ℕ) := width N * (3*N.factorial*limit N)
def terms (N i : ℕ) := if N < i then 3*limit N * smaller N ^ (i-1) else 0
def before (N : ℕ) := 1+(N.factorial:Z)*(-Renewal.seriesOf (terms N) (span N))

theorem smaller_eq (N : ℕ) : rate N = smaller N * N.factorial := by
  unfold rate smaller piece
  ring

theorem terms_eq (N i : ℕ) :
    weight N (i+1) = N.factorial * terms N (i+1) * N.factorial^(i+1) := by
  simp only [weight,chunk,terms,piece,smaller_eq,Nat.add_sub_cancel]
  split
  · rw [mul_pow,pow_succ]
    ring
  simp

theorem scale_series (c : ℕ) (r : ℕ → ℕ) (m : ℕ) :
    substY c (Renewal.seriesOf r m) =
      Renewal.seriesOf (fun i => r i*c^i) m := by
  rw [Renewal.seriesOf,map_sum,Renewal.seriesOf]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow,subst_X,y,mul_pow]
  simp
  ring

theorem factorized (N : ℕ) : basePoly N = substY N.factorial (before N) := by
  rw [basePoly,before,map_add,map_one,map_mul,map_natCast,map_neg,scale_series,mul_neg,
    ← scaled_series,← sub_eq_add_neg]
  congr 1
  unfold Renewal.seriesOf
  apply Finset.sum_congr rfl
  intro j _
  rw [terms_eq,mul_assoc]

theorem before_one (N : ℕ) : (before N).coeff 0 = 1 := by
  rw [← Dilation.Scalar.value_at_zero N.factorial,← factorized,constant]

theorem multiples (N : ℕ) : Multiple N N.factorial :=
  fun _ p e => Nat.dvd_factorial p e

theorem free_scalar (hn : 0 < N) {A : Matrix (Fin m) (Fin m) ℤ}
    {t : Fin m → Renewal.Space (basePoly N)} (s : Model (turn A) t)
    {φ : Renewal.Space (basePoly N) →ₗ[Z] Renewal.Space (basePoly N)}
    (u : Function.Bijective φ) :
    Bridge.price (SG.rule N) A A (φ ∘ t) t = 0 := by
  revert t φ
  rw [factorized]
  intro t s φ u
  exact Dilation.Scalar.scalar hn (multiples N) (before_one N)
    (g := -Renewal.seriesOf (terms N) (span N)) rfl s u

end WilliamsSSE.Paper.Factorial
end
