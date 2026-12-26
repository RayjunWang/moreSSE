import Paper.NamedSignals
import Mathlib.Algebra.Ring.Periodic

/-! # Least period of a repeated signal as an exact point -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]
open Decoration
variable {xs : List (Request m n)} {e : D B ≃ₗ[ℤ] D A}
open scoped Fin.CommRing Fin.NatCast
variable {l : ℕ} [NeZero l] {x : Point d A} {y : Point l A} {f : Moves A B}

def stream (x : Point d A) (j : ℤ) := x.val (j:Fin d)

def Repeats (x : Point d A) (l : ℕ) :=
  0 < l ∧ Function.Periodic (stream x) (l:ℤ)

theorem repeats (x : Point d A) : ∃ l : ℕ, Repeats x l := by
  refine ⟨d,NeZero.pos _,fun j => ?_⟩
  simp only [stream,Int.cast_add,Int.cast_natCast,Fin.natCast_self,add_zero]

def reduce (x : Point d A) (l : ℕ) : Signal l m := fun i => stream x i.val

theorem reduce_at (h : Repeats x l) (j : ℤ) :
    reduce x l (j:Fin l) = stream x j := by
  have e : (l:ℤ) ∣ ((j:Fin l).val:ℤ)-j := by
    rw [← CharP.intCast_eq_zero_iff (Fin l),Int.cast_sub,Int.cast_natCast]
    exact sub_eq_zero.mpr (Fin.cast_val_eq_self _)
  obtain ⟨q,hq⟩ := e
  have a := h.2.int_mul q j
  rwa [Int.cast_id,mul_comm q,← hq,add_comm j,sub_add_cancel] at a

theorem reduced_full (h : Repeats x l) (t : ∀ i, i < l → ¬ Repeats x i) :
    Full (reduce x l) := by
  intro i hi
  by_contra z
  have r : 0 < i.val := Nat.pos_of_ne_zero fun e => z (Fin.ext e)
  refine t _ i.isLt ⟨r,fun j => ?_⟩
  rw [← reduce_at h,← reduce_at h j,Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self,hi]

theorem least_exact (x : Point d A) :
    ∃ (l : ℕ) (_ : NeZero l) (a : Exact l A), Same x a.val := by
  classical
  let l := Nat.find (repeats x)
  have h : Repeats x l := Nat.find_spec (repeats x)
  let _ : NeZero l := ⟨h.1.ne'⟩
  exact ⟨l,inferInstance,⟨⟨reduce x l,fit_other (x:=x) (reduce_at h)⟩,
      reduced_full h (fun _ e => Nat.find_min (repeats x) e)⟩,
    fun j => (reduce_at h j).symm⟩

end WilliamsSSE.Paper.Named
end
