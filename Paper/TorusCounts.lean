import Paper.TorusInsert

/-! # Replacing inversion pairs by counts -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sorting
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R M : Type} [CommRing R] [AddCommMonoid M]

open Finset

def count (l : List Slot) (a : ℕ) := (l.map Prod.snd).count a
def rangeOK (s : Finset ℕ) (l : List Slot) := ∀ x ∈ l, x.2 ∈ s

theorem counts {l : List Slot} {s : Finset ℕ} (e : rangeOK s l) (f : ℕ → M) :
    (l.map fun x => f x.2).sum = ∑ a ∈ s, count l a • f a := by
  induction l with
  | nil => simp [count]
  | cons x l ih =>
    have c (a : ℕ) : count (x::l) a • f a =
        (if x.2=a then f a else 0) + count l a • f a := by
      simp only [count,List.map_cons,List.count_cons]
      by_cases w : x.2 = a
      · simp [w,add_nsmul,add_comm]
      · simp [w]
    have q : x.2 ∈ s := e x (by simp)
    simp only [List.map_cons,List.sum_cons,ih (fun y h => e y (List.mem_cons_of_mem _ h)),
      c,sum_add_distrib,sum_ite_eq,if_pos q]

def between (c : ℕ → ℕ → M) (l t : List Slot) :=
  (l.map fun x => row c x t).sum

def blockCost (s : Finset ℕ) (c : ℕ → ℕ → M) (l t : List Slot) :=
  ∑ a ∈ s, ∑ b ∈ s, if b<a then (count l a * count t b) • c a b else 0

theorem by_count {s : Finset ℕ} {l t : List Slot} (e : rangeOK s l) (u : rangeOK s t)
    (c : ℕ → ℕ → M) : between c l t=blockCost s c l t := by
  unfold between blockCost
  change (l.map fun x => row c (0,x.2) t).sum = _
  rw [counts e (fun a => row c (0,a) t)]
  refine sum_congr rfl fun a _ => ?_
  change count l a • (t.map fun y => charge c (0,a) (0,y.2)).sum = _
  rw [counts u (fun b => charge c (0,a) (0,b)),Finset.smul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases w : a ≤ b
  · simp [charge,byLength,w,not_lt.mpr w]
  simp [charge,byLength,w,lt_of_not_ge w,mul_smul]

theorem append (c : ℕ → ℕ → M) (l t : List Slot) :
    cost c (l++t)=cost c l+between c l t+cost c t := by
  induction l with
  | nil => simp [cost,between]
  | cons x l ih =>
    have w : row c x (l++t) = row c x l + row c x t := by simp [row]
    rw [List.cons_append,cost,w,ih,cost]
    simp only [between,List.map_cons,List.sum_cons]
    ac_rfl

theorem distribute (c : ℕ → ℕ → M) (l t u : List Slot) :
    between c l (t++u)=between c l t + between c l u := by
  induction l with
  | nil => simp [between]
  | cons x l ih =>
    have w : row c x (t++u) = row c x t + row c x u := by simp [row]
    simp only [between,List.map_cons,List.sum_cons,w] at *
    rw [ih]
    ac_rfl

end WilliamsSSE.Paper.Sorting
end
