import Paper.SmallIndex
import Paper.SmallZero9
import Paper.SmallOdd9

/-! # The orders nine and twenty-seven example with lag eighteen -/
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

def A9 := smaller 8 (weight nine)
def A27 := larger 8 (blocks nine ninth)

theorem apart : ¬ WilliamsSSE.SSE A9 A27 := by
  intro e
  have w := initial_split zero9 (by decide)
  have t := (w.join ((finite_chain _ _).mp e)).join
    (reorder (numbering 8) (front 8 (blocks nine ninth))).rev
  have h := separate zero9 odd9 nine_base t
  rw [group9,AddSubgroup.mem_bot,sub_zero] at h
  exact (show labelTwo ≠ 0 from fun a => (by decide : (1:Fin 2)≠0)
    (congrFun a (Fin.last 1))) h

theorem nine_result :
    A9.1 = 9 ∧ A27.1 = 27 ∧ PrimitiveGraph A9.2 ∧ PrimitiveGraph A27.2 ∧
    Lag A27.2 A9.2
      ((incidence 8).submatrix (numbering 8) (Equiv.refl _))
      ((backward 8 (blocks nine ninth)).submatrix (Equiv.refl _) (numbering 8)) 18 ∧
    ShiftEquivalent A9 A27 ∧ ¬ WilliamsSSE.SSE A9 A27 :=
  ⟨rfl,rfl,primitive_reverse nine_base.prim,odd9.numbered_primitive nine_base,
    odd9.lag_numbered,odd9.shifted,apart⟩

end WilliamsSSE.Paper.SmallGraphs
end

