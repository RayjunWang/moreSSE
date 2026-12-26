import Paper.OrbitFinish
import Paper.OrbitScalarLimits

/-! # The extended-limit criterion on a primitive component -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}
open WilliamsSSE.Paper.Forms (Fits oneBit twoBit count)
variable {a b c K t d e : ℕ}


theorem phase_limit (p : Normal P r w x j) (h : ∀ i j, P i j ≤ 2^a)
    (s : ∀ i j, 0 < (P^q) i j) (g : ∀ i j, (P^q) i j ≤ K)
    (hA : ∀ i j, A i j ≤ 2^a) (hy : ∀ i, (y i).natAbs ≤ 2^b)
    (u : Fits k c) (b' : phaseCost (Fintype.card I) (Fintype.card J) (2^a) (2^b) ≤ k)
    (v : Drift P (phaseAt A y ι) N) :
    EventuallyNonnegative (phaseAt A y ι) ↔
      EventuallyZero (phaseAt A y ι) ∨ PositiveLimit (scalarSeq A y ι w r) := by
  have q' := v.rising p.weight
  have z := (phase_test p h s hA hy b' q').1
  exact (phase_complete p h s g hA hy u b' v).1.symm.trans
    (or_congr (zeros A y ι).1.symm (z.trans q'.positive_iff.symm))

end WilliamsSSE.Paper.Orbit
end
