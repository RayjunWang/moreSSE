import Paper.RenewalSharp

/-! # Executable matrices for all stopping levels -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Renewal
open Stationary

def entries (h k i : ℕ) :=
  (if h ≤ i ∧ i < h+k then 3 else 0) + (if i = k then 1 else 0) -
    (if i = k+1 then 1 else 0)

def exampleAt (m : ℕ) :=
  let h := m+1
  let k := 4*h.factorial
  graph (h+k-2) (entries h k)

theorem examples (m : ℕ) (hm : 2 ≤ m) :
    let A := exampleAt m
    Williams.Components.PrimitiveGraph A ∧
    (∀ d : ℕ, ∀ [NeZero d], 0 < Periods.count d A ↔ m < d) ∧
    ∃ H : Subgroup (automorphisms A), ∃ _ : H.Normal,
      (∀ x, x ∈ H ↔ WordAction x.val) ∧
      Nonempty ((automorphisms A ⧸ H) ≃* Multiplicative (SG.Vector m)) := by
  have e (h k : ℕ) : entries h k = weights h k := by
    funext i
    rw [entries,weights,window_coeff]
    split_ifs <;> omega
  have y : exampleAt m = instanceAt m := by
    simp only [exampleAt,e]
    rfl
  rw [y]
  exact sharp m hm

end WilliamsSSE.Paper.Renewal
