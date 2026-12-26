import Paper.SchurOrdered

/-! # Passing through indexed slots and summing the prices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}
open Finset Matrix
variable {n d u v : ℕ} {X : Fin n → ℕ} {Y : Fin d → ℕ}
    {A : Matrix (Fin n) (Fin d) ℤ} {C : Matrix (Fin d) (Fin n) ℤ}

def slots (Y : Fin d → ℕ) (u : ℕ) := (List.ofFn Y).drop u

theorem slots_zero (Y : Fin d → ℕ) : slots Y 0=List.ofFn Y := List.drop_zero

theorem slots_end (Y : Fin d → ℕ) : slots Y d=[] := by simp [slots]

theorem slots_next (Y : Fin d → ℕ) (i : Fin d) :
    slots Y i.val=Y i::slots Y (i.val+1) := by
  rw [slots,List.drop_eq_getElem_cons (by simp),List.getElem_ofFn]
  rfl

variable {G : Type} [AddCommMonoid G]
def tail (f : Fin d → G) (u : ℕ) := ∑ i : Fin d, if u ≤ i.val then f i else 0

theorem tail_start (f : Fin d → G) : tail f 0=∑ i, f i := by simp [tail]
theorem tail_end (f : Fin d → G) : tail f d=0 := by
  exact sum_eq_zero fun i _ => if_neg (not_le.mpr i.isLt)

theorem tail_next (f : Fin d → G) (i : Fin d) :
    tail f i.val=f i+tail f (i.val+1) := by
  have t (j : Fin d) : (if i.val ≤ j.val then f j else 0)=
      (if i=j then f j else 0)+(if i.val+1 ≤ j.val then f j else 0) := by
    by_cases w : i=j
    · subst j;simp
    have e : i.val ≠ j.val := fun h => w (Fin.ext h)
    simp [w,show i.val ≤ j.val ↔ i.val+1 ≤ j.val by omega]
  simp only [tail,t,Finset.sum_add_distrib,sum_ite_eq,mem_univ,if_true]

theorem head_next (f : Fin d → G) (i : Fin d) :
    (∑ j : Fin d, if j.val < i.val+1 then f j else 0) =
      (∑ j : Fin d, if j.val < i.val then f j else 0)+f i := by
  have t (j : Fin d) : (if j.val < i.val+1 then f j else 0)=
      (if j.val < i.val then f j else 0)+(if i=j then f j else 0) := by
    by_cases w : i=j
    · subst j;simp
    have e : i.val ≠ j.val := fun h => w (Fin.ext h)
    simp [w,show j.val < i.val+1 ↔ j.val < i.val by omega]
  simp only [t,Finset.sum_add_distrib,sum_ite_eq,mem_univ,if_true]

end WilliamsSSE.Paper.SchurLift
end
