import Paper.SecondSwap

/-! # The integer sums seen when the first k columns have been eliminated -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Second
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.PositiveDelay Williams.StationaryTriangles
open Residues Symbols Layers Scan Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n l k : ℕ} {x y : RingAt 2} {A : Matrix (Fin n) (Fin l) ℤ}
  {B : Matrix (Fin l) (Fin n) ℤ} {F : Scan.Board l 2}
variable {i u : Fin n} {j q : Fin l}

def before (k : ℕ) (f : Fin l → ℤ) : ℤ := ∑ j, if j.val < k then f j else 0

theorem before_zero (f : Fin l → ℤ) : before 0 f=0 := by simp [before]

theorem before_next (h : k < l) (f : Fin l → ℤ) :
    before (k+1) f=before k f+f ⟨k,h⟩ := by
  have a (j : Fin l) :
      (if j.val < k+1 then f j else 0) =
        (if j.val < k then f j else 0) + if j=⟨k,h⟩ then f j else 0 := by
    by_cases t : j=⟨k,h⟩
    · subst j;simp
    have v : j.val≠k := fun w => t (Fin.ext w)
    simp [t,show j.val < k+1 ↔ j.val<k by omega]
  rw [before,before]
  simp only [a,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

def partialProduct (A : Matrix (Fin n) (Fin l) ℤ) (B : Matrix (Fin l) (Fin n) ℤ)
    (i : Fin n) (j q : Fin l) := before i.val (fun u => B j u*A u q)

def returns (A : Matrix (Fin n) (Fin l) ℤ) (B : Matrix (Fin l) (Fin n) ℤ)
    (i : Fin n) (k : ℕ) := before k (fun j => A i j * B j i)

def transit (A : Matrix (Fin n) (Fin l) ℤ) (B : Matrix (Fin l) (Fin n) ℤ)
    (i : Fin n) (k : ℕ) (j : Fin l) := before k (fun q => A i q * partialProduct A B i q j)

structure Pattern (A : Matrix (Fin n) (Fin l) ℤ) (B : Matrix (Fin l) (Fin n) ℤ)
    (i : Fin n) (k : ℕ) (F : Scan.Board l 2) : Prop where
  mat (j q : Fin l) : k ≤ j.val → k ≤ q.val →
    F.a j q = (if j=q then 1 else 0) - eps*↑(partialProduct A B i j q)
  col (j : Fin l) : k ≤ j.val → F.b j= -(eps*↑(B j i))
  row (j : Fin l) : k ≤ j.val → F.c j= -↑(A i j)-eps*↑(transit A B i k j)
  endpt : F.e = 1-eps*↑(returns A B i k)

theorem initial (A : Matrix (Fin n) (Fin l) ℤ) (B : Matrix (Fin l) (Fin n) ℤ)
    (i : Fin n) : Pattern A B i 0 (Scan.start 2 A B i) := by
  constructor
  · intro j q _ _
    simp [Scan.start,partialProduct,before,Int.cast_sum,apply_ite,eps]
  · intros;rfl
  · intros;simp [Scan.start,transit,before_zero]
  simp [Scan.start,returns,before_zero]

end WilliamsSSE.Paper.Second
end
