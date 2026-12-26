import Paper.IndexDivisor
import Paper.PeriodPaths

/-!
# The missing-period product computed at the least possible cutoff
-/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.SplitIndex
open Williams Williams.Components Stationary
open WilliamsSSE.Signed (Mat)
open scoped Fin.CommRing
variable {m N d : ℕ} {A : Mat m m}

open PeriodEstimate Conjugacy

def missingList (A : Mat m m) (N : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i => 2 ≤ i.val+1 ∧ orbits A (i.val+1) = 0

def missingProduct (A : Mat m m) := ∏ i ∈ missingList A (leastCut A), (i.val+1)

theorem list_eq (A : Mat m m) (N : ℕ) : missingList A N = absent A N := by
  ext i
  simp [missingList,absent,orbits_eq,Periods.count_orbits,orbitCount]

theorem detects (a : PrimitiveGraph A) (u : ¬ (m = 1 ∧ A = 1)) (d : ℕ) :
    (∃ i ∈ missingList A (leastCut A), i.val+1 = d) ↔
    2 ≤ d ∧ ¬ ∃ x : (edgeGraph A).X, LeastPeriod x d := by
  rw [list_eq]
  constructor
  · rintro ⟨i,h,rfl⟩
    obtain ⟨_,v,w⟩ := Finset.mem_filter.mp h
    rw [← occurs,w]
    exact ⟨v,lt_irrefl _⟩
  rintro ⟨v,w⟩
  have z : d ≤ leastCut A := by
    by_contra! h
    exact w ((least_period_cut a u).1.2 d h)
  let : NeZero d := ⟨by omega⟩
  rw [← occurs] at w
  let i : Fin (leastCut A) := ⟨d-1,by omega⟩
  have hi : i.val+1 = d := Nat.sub_add_cancel (by omega)
  refine ⟨i,?_,hi⟩
  rw [absent,Finset.mem_filter]
  refine ⟨Finset.mem_univ _,?_,?_⟩
  · rwa [hi]
  have same (b c : ℕ) [NeZero b] [NeZero c] (e : b = c) :
      Periods.count b A = Periods.count c A := by subst c; rfl
  rw [same _ _ hi]
  exact Nat.eq_zero_of_not_pos w

theorem computed_product (a : PrimitiveGraph A) (u : ¬ (m = 1 ∧ A = 1)) :
    Nat.card (Partners.Fibre A) ∣ missingProduct A ∧
    Nat.card (Partners.Fibre A) * (subgroup A (leastCut A)).index ∣ missingProduct A ∧
    missingProduct A ∣ (leastCut A).factorial := by
  have t : SG.Tail A (leastCut A) := (least_cut a u).1.2
  rw [missingProduct,list_eq]
  exact ⟨classes_divide a t,product_divides a t,factorial_divisible _ _⟩

end WilliamsSSE.Paper.SplitIndex
end
