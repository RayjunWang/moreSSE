import Paper.TimeReport
import Paper.ImageLiteral

/-! # Column lattices and modular replacements in designated rows -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Matrix Finset
namespace ColumnBasis
variable {r m l k t j D : ℕ}

def lattice (A : Pivot.Z r m) : Submodule ℤ (Fin r → ℤ) :=
  LinearMap.range A.mulVecLin

theorem has_col (A : Pivot.Z r m) (i : Fin m) : A.col i ∈ lattice A :=
  ⟨Pi.single i 1,mulVec_single_one A i⟩

theorem le_of_cols {A : Pivot.Z r m} {B : Pivot.Z r l}
    (h : ∀ i, A.col i ∈ lattice B) : lattice A ≤ lattice B := by
  obtain ⟨U,e⟩ := (Minors.columns B A).mp h
  subst A
  exact fun _ q => Minors.grows U q

abbrev Wide (r m : ℕ) := Pivot.Z r (r+m)
abbrev slot (m : ℕ) (i : Fin r) := Fin.castAdd m i

variable {C : Wide r m} {x y : Fin r → ℤ}

def Keep (D k : ℕ) (C : Wide r m) :=
  ∀ i : Fin r, k ≤ i.val → C.col (slot m i) = Pi.single i (D:ℤ)

def Reserve (D k : ℕ) (A : Pivot.Z r l) :=
  ∀ i : Fin r, k ≤ i.val → Pi.single i (D:ℤ) ∈ lattice A

theorem Keep.reserve (h : Keep D k C) : Reserve D k C :=
  fun i e => h i e ▸ has_col C (slot m i)

theorem Reserve.contains {A : Pivot.Z r l} (h : Reserve D k A)
    (p : ∀ i : Fin r, i.val<k → x i=0) (q : ∀ i, (D:ℤ) ∣ x i) :
    x ∈ lattice A := by
  choose u e using q
  have g : x = ∑ i, u i • Pi.single i (D:ℤ) := by
    funext i
    rw [Finset.sum_apply,sum_eq_single i]
    · simp [e i,mul_comm]
    · intro j _ ne;simp [Pi.single_eq_of_ne ne.symm]
    · simp
  rw [g]
  apply Submodule.sum_mem
  intro i _
  by_cases t : k ≤ i.val
  · exact (lattice A).smul_mem _ (h i t)
  have b : u i • Pi.single i (D:ℤ) = (0:Fin r → ℤ) := by
    funext j
    by_cases d : j=i
    · subst j
      simp only [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,Pi.zero_apply]
      rw [mul_comm,← e,p i (by omega)]
    · simp [Pi.single_eq_of_ne d]
  rw [b]
  exact (lattice A).zero_mem

def shrink (D k : ℕ) (x : Fin r → ℤ) (i : Fin r) :=
  if k ≤ i.val then x i % (D:ℤ) else x i

theorem Reserve.shrink {A : Pivot.Z r l} (h : Reserve D k A) (x : Fin r → ℤ) :
    ColumnBasis.shrink D k x ∈ lattice A ↔ x ∈ lattice A := by
  have e : x-ColumnBasis.shrink D k x ∈ lattice A := by
    apply h.contains
    · intro i t;simp [ColumnBasis.shrink,not_le.mpr t]
    intro i
    simp only [Pi.sub_apply,ColumnBasis.shrink]
    split
    · exact (Int.mod_modEq _ _).dvd
    · simp
  constructor
  · intro a;simpa only [sub_add_cancel] using (lattice A).add_mem e a
  · intro a;simpa only [sub_sub_cancel] using (lattice A).sub_mem a e

end ColumnBasis

end WilliamsSSE.Paper.Fast
end
