import Paper.CentralScalar
import Paper.CentralDetect
import Mathlib.FieldTheory.Finite.Basic

/-! # Residue-line parity characters -/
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

def residueBit (e : ℕ) (x : ZMod p) : Bit := if x^e=1 then 0 else 1

theorem alternative [Fact p.Prime] {e : ℕ} (w : p-1=e+e) (x : (ZMod p)ˣ) :
    (x:ZMod p)^e=1 ∨ (x:ZMod p)^e= -1 := by
  apply sq_eq_one_iff.mp
  rw [sq,← pow_add,← w]
  exact ZMod.pow_card_sub_one_eq_one x.ne_zero

def residueTest [Fact p.Prime] {e : ℕ} (w : p-1=e+e) : Test (ZMod p)ˣ where
  toFun x := Multiplicative.ofAdd (residueBit e (x:ZMod p))
  map_one' := by
    change Multiplicative.ofAdd (residueBit e (1:ZMod p))=1
    rw [residueBit,one_pow,if_pos rfl];rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (residueBit e ((x:ZMod p)*(y:ZMod p))) =
      Multiplicative.ofAdd (residueBit e (x:ZMod p)+residueBit e (y:ZMod p))
    congr 1
    unfold residueBit
    rw [mul_pow]
    rcases alternative w x with f|f
    · simp [f]
    rcases alternative w y with d|d
    · simp [d]
    rw [f,d,neg_mul_neg,one_mul,if_pos rfl,twice]

def test (b : Bool) (c : Cyclic A g) (s : 0 < n) (q : p.Prime)
    {e : ℕ} (w : p-1=e+e) {a : ZMod p} (t : Relation g a) : Test (group A b) :=
  letI : Fact p.Prime := ⟨q⟩
  (residueTest w).comp (lines b c s t)

theorem test_value (c : Cyclic A g) (s : 0 < n) (q : p.Prime)
    {e : ℕ} (w : p-1=e+e) {a : ZMod p} (t : Relation g a) (x : group A b) :
    (test b c s q w t x).toAdd=residueBit e (firstEntry s a (c.transport (matrix x))) := rfl

end WilliamsSSE.Paper.Central
end
