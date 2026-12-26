import Paper.IndexFormula
import Paper.RenewalExample
import Paper.FactorFamily

/-! # Both extreme distributions in the factorial bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SplitIndex
open Williams Williams.Components Stationary
open WilliamsSSE.Signed (Mat)
variable {m N d : ℕ} {A : Mat m m}
open scoped Fin.CommRing

theorem renewal (p : 2 ≤ N) :
    let B := Renewal.exampleAt N
    Nat.card (Partners.Fibre B) = 1 ∧ (subgroup B N).index = N.factorial := by
  let B := Renewal.exampleAt N
  obtain ⟨a,t,H,n,w,⟨e⟩⟩ := Renewal.examples N p
  have h : SG.Tail B N := fun d _ => (t d).mpr
  have hh : subgroup B N = H := Subgroup.ext fun z => (word_iff a h z).trans (w z).symm
  have k : (subgroup B N).index = N.factorial := by
    rw [hh, Subgroup.index_eq_card,Nat.card_congr e.toEquiv]
    exact Layers.vectors_card N
  have l := product a h
  rw [k] at l
  have u := l.le.trans ((missing B N).trans (factorial B N))
  have i := Nat.card_pos (α := Values B N)
  rw [← l] at i
  have j := Nat.le_of_mul_le_mul_right (b := 1) (by simpa only [one_mul] using u)
    (Nat.factorial_pos N)
  exact ⟨le_antisymm j (Nat.pos_of_mul_pos_right i),k⟩

theorem opposite (p : 2 ≤ N) :
    let B := (Factorial.source N).2
    Nat.card (Partners.Fibre B) = N.factorial ∧ (subgroup B N).index = 1 := by
  let B := (Factorial.source N).2
  obtain ⟨_,_,a,_,t,c,r,_⟩ := Factorial.family p
  have h : SG.Tail B N := fun d _ => (t d).mpr
  have f : subgroup B N = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := (realizeEquiv B).surjective x
    exact (word_iff a h _).mpr ((action_realized y).mpr (r y))
  exact ⟨c,f.symm ▸ Subgroup.index_top⟩

end WilliamsSSE.Paper.SplitIndex
end
