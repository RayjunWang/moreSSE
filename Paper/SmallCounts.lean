import Paper.SmallTen
import Paper.SmallNine

/-! # Counting the orbits, the fibres and the remaining period-three group -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial Matrix
open Factorial WilliamsSSE.Periods
open Williams.Components

theorem cycles : Fintype.card (wheel 2 A10.2).Base = 42 := by
  have h : count 2 A10.2 = 84 := count10.2.1
  rw [count_orbits] at h
  omega

theorem third_quotient :
    Nonempty ((SG.Vector 3 ⧸ SG.group A10.2 3) ≃+ Fin 3) := by
  have e : SG.group A10.2 3 = thirdDigit.ker := group10
  rw [e]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective thirdDigit third_onto⟩

theorem short_nine (d : ℕ) [NeZero d] :
    0 < count d A9.2 ↔ 2 < d := by
  change 0 < count d (scalar 8 (weight nine)) ↔ _
  have h (i : ℕ) (t : 8 < i) : weight nine (i+1)=0 :=
    beyond 0 (show nine.length ≤ i from t)
  rw [scalar_count h,Renewal.periods band9]
  rfl

theorem nine_size : Nat.card (Partners.Classes A9) = 2 := by
  have h : SG.Tail (scalar 8 (weight nine)) 2 := fun d _ => (short_nine d).mpr
  have e := odd9.index nine_base h
  rw [group9,AddSubgroup.index_bot,Layers.vectors_card] at e
  exact e.trans (by decide)

end WilliamsSSE.Paper.SmallGraphs
end
