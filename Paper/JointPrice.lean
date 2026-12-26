import Paper.JointNames
import Paper.SaturationRealize

/-! # Counting marked primitive partners before division by self-equivalences -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A₀ P₀ : Matrix I I ℕ} {B₀ Q₀ : Matrix J J ℕ} {C₀ : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

open Stationary (Rep Values value action chosen chosen_spec value_of_cost)
open Signed (Mat)
open SG (Tail WordCost)
variable {N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l}

theorem live (t : PrimitiveGraph A₀) : Recurrent A₀ := by
  obtain ⟨_,p,hp,q⟩ := t
  exact fun i => ⟨p,hp,q i i⟩

theorem price_equal (x : Rep A B) (y : Rep A C) (N : ℕ) (r : Realizes B C (x.V*y.U)) :
    value N (action x) = value N (action y) := by
  obtain ⟨b,z⟩ := SG.exists_cost N x.lag.flip
  have h := SG.necessary r (WordCost.add x.lag.right z (chosen_spec N y))
  rw [← SG.same_group x.lag] at h
  have w := WordCost.add x.lag.left (chosen_spec N x) z
  rw [x.lag.first] at w
  have d := SG.necessary (word (Word.delay A x.k)) w
  rw [value_of_cost (chosen_spec N x),value_of_cost (chosen_spec N y),
    ← sub_eq_zero,← QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff]
  rw [show chosen N x - chosen N y = chosen N x + b - (b + chosen N y) by abel]
  exact (SG.group _ _).sub_mem d h

theorem price_test (ha : PrimitiveGraph A) (h : Tail A N)
    (x : Rep A B) (y : Rep A C) (rb : Recurrent B) (rc : Recurrent C) :
    Realizes B C (x.V*y.U) ↔ value N (action x) = value N (action y) := by
  refine ⟨price_equal x y N,fun t => ?_⟩
  apply Partners.cross h (x.lag.primitive rb ha) (y.lag.primitive rc ha)
    x.lag y.lag (chosen_spec N x) (chosen_spec N y)
  rw [← QuotientAddGroup.eq_zero_iff,QuotientAddGroup.mk_sub,
    ← value_of_cost (x:=x) (chosen_spec N x),← value_of_cost (x:=y) (chosen_spec N y),t,sub_self]

def number (x : Mark A) := (Fintype.equivFin x.target).symm

def matrix (x : Mark A) := x.B.submatrix (number x) (number x)

def record (x : Mark A) : Rep A (matrix x) :=
  ⟨_,_,x.n,0,Corners.lag_change x.lag (Equiv.refl _) (number x)⟩

theorem record_test (x y : Mark A) :
    Realizes (matrix x) (matrix y) ((record x).V * (record y).U) ↔ Same x y :=
  compare_names (number x) (number y) (Equiv.refl _)

def bill (N : ℕ) (x : Mark A) := value N (action (record x))

theorem bill_test (ha : PrimitiveGraph A) (h : Tail A N) (x y : Mark A) :
    Same x y ↔ bill N x = bill N y :=
  (record_test x y).symm.trans (price_test ha h _ _
    (Corners.rec_change x.live (number x)) (Corners.rec_change y.live (number y)))

end WilliamsSSE.Paper.Joint
end
