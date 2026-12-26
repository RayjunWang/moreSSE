import Paper.SmallLabels

/-! # The two scalar polynomials and their factorizations -/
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
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}
variable {l : List ℕ} {c : PairTable}

def nine : List ℕ := [0,0,30,56,212,263,556,336,576]
def ten : List ℕ := [0,42,0,1491,10584,12572,177984,523152,169344,5334336]

def quartic : Z := 1+2*X+6*X^2+5*X^3+12*X^4
def cubic : Z := 1+3*X+4*X^2+84*X^3

theorem nine_factor : denominator nine = Theta.factor 4 * quartic^2 := by
  norm_num [denominator,nine,quartic,Theta.factor,poly,sequence]
  ring

theorem ten_factor : denominator ten = Theta.factor 9 * cubic^3 := by
  norm_num [denominator,ten,cubic,Theta.factor,poly,sequence]
  ring

theorem quartic_zero : quartic.coeff 0=1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [quartic]

theorem cubic_zero : cubic.coeff 0=1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [cubic]

def Supported (l : List ℕ) (c : PairTable) (m d r : ℕ) : Prop :=
  (∀ n : Fin (m+1), ∀ i j, blocks l c n.val i j = 0 ↔ weight l (n.val+1)=0) ∧
  (∀ n : Fin (m+1), ∀ i j, |correction c n.val i j| ≤ (r:ℤ)) ∧
  (∀ n : Fin d, ∀ i j, correction c n.val i j=0)

end WilliamsSSE.Paper.SmallGraphs
end

