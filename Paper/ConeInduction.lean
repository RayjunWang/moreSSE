import Paper.ConeChunk
import Paper.ConeMix

/-! # An additive induction principle for one equation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cone
open Finset
open scoped Classical
variable {I J K : Type} [Fintype I] {n m b c k d : ℕ}
  {x y z : I → ℕ} {w : I → ℤ}

theorem mass_pos (a : x ≠ 0) : 0 < ∑ i, x i := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp a
  exact (Nat.pos_of_ne_zero h).trans_le
    (single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem build (p : Bound w b) (q : Fintype.card I ≤ n) {P : (I → ℕ) → Prop}
    (z : P 0) (step : ∀ y t, P y → P t → P (y+t))
    (base : ∀ y, value w y = 0 → Limit y (singleCap n b) → P y)
    (h : value w x = 0) : P x := by
  generalize a : ∑ i, x i = d
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases t : x = 0
    · exact t.symm ▸ z
    obtain ⟨y,u,v,e,l⟩ := chunk h p q t
    have eq : y + (x-y) = x := by
      ext i
      exact Nat.add_sub_of_le (u i)
    have f := congrArg (value w) eq
    rw [add_value,e,zero_add,h] at f
    have g := congrArg (fun r : I → ℕ => ∑ i, r i) eq
    simp only [Pi.add_apply,sum_add_distrib] at g
    have := mass_pos v
    have small : ∑ i, (x-y) i < d := by
      rw [← a,← g]
      exact Nat.lt_add_of_pos_left this
    rw [← eq]
    exact step _ _ (base y e l) (ih _ small f rfl)

def solves (s : Finset (I → ℤ)) (x : I → ℕ) := ∀ w ∈ s, value w x = 0

theorem empty (x : I → ℕ) : Made (solves ∅) 1 x := by
  apply build (w:=fun _ => 0) (b:=0) (n:=Fintype.card I)
    (fun _ => by simp) le_rfl made_zero (fun _ _ => Made.add)
  · intro y _ p
    refine basic (by simp [solves]) ?_
    simpa [singleCap] using p
  simp [value]

end WilliamsSSE.Paper.Cone
end
