import Paper.LinearSpan
import Mathlib.Order.WellQuasiOrder

/-! # The comparison used to discard an unnecessary sum -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}

/-- Two natural coordinates store the sign and magnitude of the current equation. -/
def key (w : I → ℤ) (x : I → ℕ) : (I → ℕ) × ℕ × ℕ :=
  (x,(value w x).toNat,(-value w x).toNat)

def Covers (w : I → ℤ) (x y : I → ℕ) : Prop := key w x ≤ key w y

instance coversDec (w : I → ℤ) (x y : I → ℕ) : Decidable (Covers w x y) := by
  unfold Covers
  rw [Prod.le_def,Prod.le_def,Pi.le_def]
  infer_instance

theorem covers_iff : Covers w x y ↔ x ≤ y ∧
    ((0 ≤ value w x ∧ value w x ≤ value w y) ∨
      (value w y ≤ value w x ∧ value w x ≤ 0)) := by
  simp only [Covers,Prod.le_def,key]
  exact and_congr_right fun _ => by omega

theorem Covers.le (p : Covers w x y) : x ≤ y := (covers_iff.mp p).1

theorem Covers.trans (p : Covers w x y) (q : Covers w y z) : Covers w x z :=
  le_trans (show key w x ≤ key w y from p) q

theorem comparable (w : I → ℤ) (f : ℕ → I → ℕ) :
    ∃ i j, i < j ∧ Covers w (f i) (f j) :=
  wellQuasiOrdered_le (fun n => key w (f n))

def volume (x : I → ℕ) := ∑ i, x i

theorem volume_strict (p : x ≤ y) (q : x ≠ y) : volume x < volume y := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp q
  exact Finset.sum_lt_sum (fun j _ => p j) ⟨i,mem_univ _,lt_of_le_of_ne (p i) h⟩

end WilliamsSSE.Paper.Generators
end
