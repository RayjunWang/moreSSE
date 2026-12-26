import Paper.CentralFaithful
import Paper.CentralUnits

/-! # A sufficient rank and residue test for vanishing of the self-character -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
variable {g : Fin n → ℤ} {z : R}
open NumberField

def Profile (g : Fin n → ℤ) (d : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (t : 𝓞 K),
    Odd (Module.finrank ℚ K) ∧ NumberField.Units.rank K ≤ d ∧ Relation g t ∧ Free n t

theorem self_test (c : Cyclic A g) (s : 0 < n) (w : Profile g d)
    (v : Fin d → Test (group A b)) (x : Fin d → group A b)
    (neg : ∀ y : group A b, matrix y= -1 → parity A b y=1 ∧ ∀ i, v i y=1)
    (off : ∀ i, parity A b (x i)=1)
    (unit : ∀ i j, (v i (x j)).toAdd=if j=i then (1:Bit) else 0)
    (y : group A b) : charge y=0 := by
  obtain ⟨K,_,_,t,o,r,p,q⟩ := w
  exact parity_zero (test_units o (lines b c s p) (faithful c s p q) r (parity A b) v x
    (fun y e => neg y (negative c s p q y e)) off unit y)

theorem ordered_sign [NeZero n] (a : IsUnit (ints A)) (x : group A true) :
    matrix x ≠ -1 := by
  intro t
  obtain ⟨k,B,y⟩ := (x.property.2 rfl).1
  change matrix x * ints A ^ k=ints B at y
  rw [t,neg_mul,one_mul,← ints_pow] at y
  have z : ints (A^k)=0 := by
    ext i j
    have q := congrFun (congrFun y i) j
    change -((A^k) i j : ℤ)=(B i j:ℤ) at q
    change ((A^k) i j:ℤ)=0
    omega
  rw [ints_pow] at z
  exact (a.pow k).ne_zero z

end WilliamsSSE.Paper.Central
end
