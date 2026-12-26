import Paper.Stationary
import Mathlib.Algebra.Colimit.Module
import Mathlib.LinearAlgebra.StdBasis

/-!
# Direct limits, levels and time

The stationary group is the usual module direct limit over the natural
numbers. Its positive cone consists of classes with a nonnegative
representative at some level. Raising a matrix equality at a level
requires just one common power for all the columns.
-/

set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)

variable {m n : ℕ} {A : Mat m m} {B : Mat n n} {U V : Mat m n}

abbrev Column (n : ℕ) := Fin n → ℤ

def bond (A : Mat m m) (i j : ℕ) (_ : i ≤ j) : Column m →ₗ[ℤ] Column m :=
  toLin' (ints (A^(j-i)))

instance directed (A : Mat m m) : DirectedSystem (fun _ : ℕ => Column m) (bond A · · ·) where
  map_self := by
    intro i x
    change ints (A^(i-i)) *ᵥ x = x
    rw [ints_pow,Nat.sub_self,pow_zero,one_mulVec]
  map_map := by
    intro k j i hij hjk x
    simp only [bond,toLin'_apply,mulVec_mulVec,← ints_mul,← pow_add,
      show k-j+(j-i)=k-i by omega]

abbrev D (A : Mat m m) := Module.DirectLimit (fun _ : ℕ => Column m) (bond A)

def atLevel (A : Mat m m) (i : ℕ) : Column m →ₗ[ℤ] D A :=
  Module.DirectLimit.of ℤ ℕ (fun _ => Column m) (bond A) i

theorem represent (z : D A) : ∃ (i : ℕ) (x : Column m), atLevel A i x = z :=
  Module.DirectLimit.exists_of z

theorem raise_to (i j : ℕ) (h : i ≤ j) (x : Column m) :
    atLevel A j (ints (A^(j-i)) *ᵥ x) = atLevel A i x :=
  Module.DirectLimit.of_f (G:=fun _ : ℕ => Column m) (f:=bond A) (hij:=h)

theorem raise_by (i a : ℕ) (x : Column m) :
    atLevel A (i+a) (ints (A^a) *ᵥ x) = atLevel A i x := by
  simpa only [Nat.add_sub_cancel_left] using raise_to (A:=A) i (i+a) (by omega) x

theorem eventual {i : ℕ} {x y : Column m} (h : atLevel A i x = atLevel A i y) :
    ∃ l : ℕ, ints (A^l) *ᵥ x = ints (A^l) *ᵥ y := by
  obtain ⟨j,_,e⟩ := Module.DirectLimit.exists_eq_of_of_eq (G:=fun _ : ℕ => Column m)
    (f:=bond A) h
  exact ⟨j-i,e⟩

theorem eventual_matrix (i : ℕ)
    (h : ∀ x, atLevel A i (ints U *ᵥ x) = atLevel A i (ints V *ᵥ x)) :
    ∃ l : ℕ, A^l * U = A^l * V := by
  choose l hl using fun j : Fin n => eventual (h (Pi.single j 1))
  let t := Finset.univ.sup l
  refine ⟨t,ints_inj ?_⟩
  ext a j
  have hj : l j ≤ t := Finset.le_sup (f:=l) (Finset.mem_univ j)
  have hh := congrArg (fun z => ints (A^(t-l j)) *ᵥ z) (hl j)
  simp only [mulVec_mulVec,← ints_mul,← Matrix.mul_assoc,← pow_add,
    Nat.sub_add_cancel hj] at hh
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hh
  exact congrFun hh a

def cone (A : Mat m m) (z : D A) : Prop :=
  ∃ i x, (∀ j, 0 ≤ x j) ∧ atLevel A i x = z

theorem nonnegative (U : Mat m n) {x : Column n} (hx : ∀ i, 0 ≤ x i) :
    ∀ j, 0 ≤ (ints U *ᵥ x) j := by
  intro j
  change 0 ≤ ∑ i, ints U j i * x i
  exact Finset.sum_nonneg fun i _ => mul_nonneg (good_ints U j i) (hx i)

/-- The time variable t sends level i to level i+1. -/
def time (A : Mat m m) : D A →ₗ[ℤ] D A :=
  Module.DirectLimit.lift ℤ ℕ _ (bond A) (fun i => atLevel A (i+1)) (by
    intro i j hij x
    simpa only [Nat.add_sub_add_right,bond,toLin'_apply] using
      raise_to (A:=A) (i+1) (j+1) (by omega) x)

@[simp] theorem time_at (i : ℕ) (x : Column m) :
    time A (atLevel A i x) = atLevel A (i+1) x :=
  Module.DirectLimit.lift_of _ _ _

/-- This is the action on columns from B to A. It is the inverse
orientation to the forward map on the edge shifts. -/
def delayed (a : ℕ) (h : A*U=U*B) : D B →ₗ[ℤ] D A :=
  Module.DirectLimit.lift ℤ ℕ _ (bond B)
    (fun i => (atLevel A (i+a)).comp (toLin' (ints U))) (by
      intro i j hij x
      simp only [bond,LinearMap.comp_apply,toLin'_apply,mulVec_mulVec,← ints_mul,
        ← Components.commute h]
      have hh := raise_to (A:=A) (i+a) (j+a) (by omega) (ints U *ᵥ x)
      rw [Nat.add_sub_add_right,mulVec_mulVec,← ints_mul] at hh
      exact hh)

theorem delayed_at (a : ℕ) (h : A*U=U*B) (i : ℕ) (x : Column n) :
    delayed a h (atLevel B i x) = atLevel A (i+a) (ints U *ᵥ x) :=
  Module.DirectLimit.lift_of _ _ _

theorem delayed_time (a : ℕ) (h : A*U=U*B) (z : D B) :
    delayed a h (time B z) = time A (delayed a h z) := by
  obtain ⟨i,x,rfl⟩ := represent z
  rw [time_at,delayed_at,delayed_at,time_at,Nat.add_right_comm]

theorem delayed_cone (a : ℕ) (h : A*U=U*B) {z : D B} (hz : cone B z) :
    cone A (delayed a h z) := by
  obtain ⟨i,x,hx,rfl⟩ := hz
  exact ⟨i+a,_,nonnegative U hx,(delayed_at a h i x).symm⟩

theorem time_unit (A : Mat m m) :
    let s := delayed 0 (show A*A=A*A from rfl)
    Function.LeftInverse s (time A) ∧ Function.RightInverse s (time A) := by
  dsimp only
  constructor <;> intro z <;> obtain ⟨i,x,rfl⟩ := represent z <;>
    simp only [time_at,delayed_at,Nat.add_zero] <;>
    simpa only [pow_one] using raise_by (A:=A) i 1 x

end WilliamsSSE.Paper.Stationary
end
