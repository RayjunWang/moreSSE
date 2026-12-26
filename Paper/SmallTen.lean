import Paper.SmallIndex
import Paper.SmallZero10
import Paper.SmallMinus10
import Paper.SmallPlus10

/-! # Three distinct classes and exhaustion at period three -/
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
open WilliamsSSE.Periods

def choices : Fin 3 → PairTable := ![zeroTable,other,tenth]
def charge : Fin 3 → SG.Vector 3 := ![0,-labelThree,labelThree]

theorem matrix_data (i : Fin 3) :
    Data 9 (weight ten) (part ten) (blocks ten (choices i)) (twoRows (choices i)) (charge i) := by
  fin_cases i
  · exact zero10
  · exact minus10
  exact plus10

theorem digit_charge (i : Fin 3) : thirdDigit (charge i) = -i := by
  fin_cases i <;> decide +kernel

def A10 := smaller 9 (weight ten)
def A30 (i : Fin 3) := larger 9 (blocks ten (choices i))

theorem distinct (i j : Fin 3) (h : WilliamsSSE.SSE (A30 i) (A30 j)) : i=j := by
  have t := numbered (matrix_data i) (matrix_data j) ten_base h
  rw [group10,AddMonoidHom.mem_ker,map_sub,sub_eq_zero,digit_charge,digit_charge,neg_inj] at t
  exact t.symm

theorem size : Nat.card (Partners.Classes A10) = 3 := by
  have h := zero10.index ten_base tail10
  rw [group10,third_index] at h
  exact h

def genus (i : Fin 3) : Partners.Classes A10 :=
  Partners.point ⟨A30 i,(matrix_data i).shifted⟩

theorem complete : Function.Bijective genus := by
  let _ := Fintype.ofFinite (Partners.Classes A10)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h =>
    distinct i j (Partners.point_eq.mp h),?_⟩
  rw [Fintype.card_fin,← Nat.card_eq_fintype_card,size]

theorem exhaustive (Y : Square) (h : ShiftEquivalent A10 Y) :
    ∃! i, WilliamsSSE.SSE (A30 i) Y := by
  obtain ⟨v,e⟩ := complete.2 (Partners.point ⟨Y,h⟩)
  refine ⟨v,Partners.point_eq.mp e,?_⟩
  intro z t
  exact complete.1 ((show genus z = Partners.point ⟨Y,h⟩ from
    Partners.point_eq.mpr t).trans e.symm)

theorem ten_result :
    A10.1 = 10 ∧ PrimitiveGraph A10.2 ∧
    count 1 A10.2=0 ∧ count 2 A10.2=84 ∧ count 3 A10.2=0 ∧
    SG.Tail A10.2 3 ∧ SG.group A10.2 3 = thirdDigit.ker ∧
    Nat.card (Partners.Classes A10)=3 ∧
    (∀ i, (A30 i).1 = 30 ∧ PrimitiveGraph (A30 i).2 ∧ ShiftEquivalent A10 (A30 i) ∧
      Lag (A30 i).2 A10.2 ((incidence 9).submatrix (numbering 9) (Equiv.refl _))
        ((backward 9 (blocks ten (choices i))).submatrix (Equiv.refl _) (numbering 9)) 20) ∧
    (∀ i j, WilliamsSSE.SSE (A30 i) (A30 j) → i=j) ∧
    ∀ Y : Square, ShiftEquivalent A10 Y → ∃! i, WilliamsSSE.SSE (A30 i) Y :=
  ⟨rfl,primitive_reverse ten_base.prim,count10.1,count10.2.1,count10.2.2,tail10,group10,size,
    fun i => ⟨rfl,(matrix_data i).numbered_primitive ten_base,(matrix_data i).shifted,
      (matrix_data i).lag_numbered⟩,distinct,exhaustive⟩

end WilliamsSSE.Paper.SmallGraphs
end

