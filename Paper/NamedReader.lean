import Paper.NamedSeek
import Paper.NamedCriterion

/-! # A total verified implementation of the signed character reader -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open WilliamsSSE.Signed (Digits read read_onto)
variable {S : ZMat m m} {T : ZMat n n}

def first (N : ℕ) (p : Lag A B U V k) : ℕ × SG.Vector N :=
  (seek N A B U (Nat.find (seeks N p))).get (Nat.find_spec (seeks N p))

theorem first_spec (N : ℕ) (p : Lag A B U V k) :
    Chain (SG.rule N) (ints A) (ints B) (ints (A^(first N p).1*U)) (first N p).2 := by
  apply seek_sound (i:=Nat.find (seeks N p))
  exact (Option.some_get (Nat.find_spec (seeks N p))).symm

def reader (N : ℕ) : Reader N where
  clock A := cost N (ints A) (ints 1)
  lag p := first N p
  exact_clock _ := cost_eq N _ _
  exact_lag p := first_spec N p

end WilliamsSSE.Paper.Named
end
