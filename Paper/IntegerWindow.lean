import Paper.PerronSampleBits

/-! # Integer test of the identically zero tail -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}
  {D : ℕ} {u : ℤ} {y' : I → ℤ}
  {B : Matrix J J ℕ} {ι : I → J} {z : J → ℤ} {L N c : ℕ}
open WilliamsSSE.Paper.Forms (Fits count oneBit twoBit)

def zeroTest (B : Matrix J J ℕ) (z : J → ℤ) (ι : I → J) : Bool :=
  decide (∀ t : Fin (Fintype.card J), ∀ i, shifted B z (Fintype.card J+t.val) (ι i) = 0)

omit [DecidableEq I] in
theorem zero_test (B : Matrix J J ℕ) (z : J → ℤ) (ι : I → J) :
    zeroTest B z ι = true ↔ ZeroWindow (phaseAt B z ι) (Fintype.card J) := by
  rw [zeroTest,decide_eq_true_eq]
  constructor
  · intro b t g y
    funext i
    change iterateColumn B z t (ι i) = 0
    rw [← shifted_real,Int.cast_eq_zero]
    have a := b ⟨t-Fintype.card J,by omega⟩ i
    simpa only [Nat.add_sub_of_le g] using a
  intro e j i
  have d := congrFun (e (Fintype.card J+j.val) (by omega) (by omega)) i
  change iterateColumn B z _ (ι i) = 0 at d
  rwa [← shifted_real,Int.cast_eq_zero] at d

def phaseTest (A : Matrix I I ℕ) (B : Matrix J J ℕ) (z : J → ℤ) (ι : I → J) (a b c : ℕ) :=
  zeroTest B z ι || scalarTest A B z ι a b c

theorem phase_test (p : Normal A r w x i) (v : ∀ i j, A i j ≤ 2^c) (y : ∀ i j, 0 < (A^q) i j)
    (ι : I → J) (a' : ∀ i j, B i j ≤ 2^a) (b' : ∀ i, (z i).natAbs ≤ 2^b) :
    phaseTest A B z ι a b c = true ↔ Accept B z ι w r := by
  rw [phaseTest,Bool.or_eq_true,zero_test,scalar_test p v y ι a' b']
  rfl

end WilliamsSSE.Paper.PerronTest
end
