import Paper.TorusCounts

/-! # Sorting a list of blocks, each already sorted by length -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sorting
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R M : Type} [CommRing R] [AddCommMonoid M]

open Finset
variable {s : Finset ℕ} {l : List Slot} {w : List (List Slot)}

def vertexCost (s : Finset ℕ) (c : ℕ → ℕ → M) : List (List Slot) → M
  | [] => 0
  | l::ls => (ls.map (blockCost s c l)).sum + vertexCost s c ls

theorem all_between (c : ℕ → ℕ → M) (h : rangeOK s l)
    (e : ∀ t ∈ w, rangeOK s t) :
    between c l w.flatten=(w.map (blockCost s c l)).sum := by
  induction w with
  | nil => simp [between,row]
  | cons t w ih =>
    rw [List.flatten_cons,distribute,by_count h (e t (by simp)),ih
      (fun u g => e u (List.mem_cons_of_mem _ g)),List.map_cons,List.sum_cons]

theorem blocks (c : ℕ → ℕ → M)
    (e : ∀ t ∈ w, rangeOK s t ∧ t.Pairwise byLength) :
    cost c w.flatten=vertexCost s c w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have h := e t (by simp)
    have d := fun u g => e u (List.mem_cons_of_mem t g)
    rw [List.flatten_cons,append,free c h.2,zero_add,ih d,
      all_between c h.1 (fun u g => (d u g).1),vertexCost]

theorem formula (r : Reading R M) (k : ℕ)
    (e : ∀ t ∈ w, rangeOK s t ∧ t.Pairwise byLength)
    (kn : k ∉ w.flatten.map Prod.fst) (nd : (w.flatten.map Prod.fst).Nodup) :
    r.word k w.flatten = r.out (vertexCost s r.pair w) *
      r.word k (w.flatten.insertionSort byLength) := by
  rw [r.sorting k w.flatten kn nd,blocks r.pair e]

end WilliamsSSE.Paper.Sorting
end
