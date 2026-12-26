import Paper.LinearForm
import Paper.LinearSystem
import Paper.LinearSlice

/-! # Computing affine images of solutions of affine equations -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.LinearSets
open Finset
variable {I J K : Type} {M N : Type} [AddCommMonoid M] [AddCommMonoid N]


def tail (I : Type) : Ext I →+ (I → ℕ) where
  toFun z i := z (some i)
  map_zero' := rfl
  map_add' _ _ := rfl

def point (x : I → ℕ) : Ext I
  | none => 1
  | some i => x i

def homogeneous (f : Form (I → ℕ) M) : Ext I →+ M where
  toFun z := z none • f.base + f.dir (tail I z)
  map_zero' := by simp
  map_add' z y := by
    simp only [Pi.add_apply,add_smul,map_add]
    ac_rfl

theorem homogeneous_eq (f : Form (I → ℕ) M) {z : Ext I} (h : z none = 1) :
    homogeneous f z = f.eval (tail I z) := by
  change z none • f.base + f.dir (tail I z) = _
  rw [h,one_smul];rfl

def forget (g : Form (I → ℕ) M) : Form (Ext I) M :=
  ⟨g.base,g.dir.comp (tail I)⟩

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq M]
  (f g : Form (I → ℕ) (J → ℕ)) (r : Form (I → ℕ) M)

def solve : ListOf M :=
  (forget r).push (slice (solutions (homogeneous f) (homogeneous g)))

theorem solve_iff {y : M} :
    Member (solve f g r) y ↔ ∃ x, f.eval x = g.eval x ∧ r.eval x = y := by
  rw [solve,Form.push_iff]
  constructor
  · rintro ⟨z,h,t⟩
    obtain ⟨a,p⟩ := slice_iff.mp h
    have b := (span_iff _ _).mp a
    rw [homogeneous_eq _ p,homogeneous_eq _ p] at b
    exact ⟨_,b,t⟩
  · rintro ⟨x,e,t⟩
    refine ⟨point x,slice_iff.mpr ⟨(span_iff _ _).mpr ?_,rfl⟩,t⟩
    have q : point x none = 1 := rfl
    rw [homogeneous_eq _ q,homogeneous_eq _ q]
    exact e

end WilliamsSSE.Paper.LinearSets
