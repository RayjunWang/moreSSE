import Paper.LocalityDelete

/-! # The two new boundary levels of the delay construction -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}

abbrev Half (H : ℕ) (I : Type) := {z : Site (H+1) I // -(H:ℤ) ≤ height z}

def big (H : ℕ) (I : Type) : Half H I ↪ Site (H+1) I :=
  ⟨Subtype.val,Subtype.val_injective⟩

def small (H : ℕ) (I : Type) : Site H I ↪ Half H I where
  toFun z :=
    ⟨(⟨z.1.val,by
      obtain ⟨a,b⟩ := z.1.property
      constructor <;> omega⟩,z.2),z.1.property.1⟩
  inj' := by
    intro x y t
    exact Prod.ext (Subtype.ext (congrArg (fun z : Half H I => z.val.1.val) t))
      (congrArg (fun z : Half H I => z.val.2) t)

omit [Fintype I] [DecidableEq I] in
theorem top {j : Half H I} (h : ∀ k, small H I k ≠ j) : (H:ℤ) < height j.val := by
  by_contra! b
  let k : Site H I := (⟨height j.val,j.property,b⟩,j.val.2)
  exact h k (Subtype.ext (Prod.ext (Subtype.ext rfl) rfl))

omit [Fintype I] [DecidableEq I] in
theorem bottom {j : Site (H+1) I} (h : ∀ k, big H I k ≠ j) : height j < -(H:ℤ) := by
  by_contra! b
  exact h ⟨j,b⟩ rfl

omit [Fintype I] [DecidableEq I] in
theorem top_zero (a : I → M) (j : Half H I) (h : ∀ k, small H I k ≠ j) :
    (labels (H+1) a ∘ big H I) j = 0 := by
  have t : 0 < height j.val := (Nat.cast_nonneg H).trans_lt (top h)
  exact if_neg t.not_ge

theorem site_entry (P : Matrix I I Z) (i j : Site H I) :
    companion H P i j = (if height i = height j+1 then (1:Block I) else 0) i.2 j.2 +
      (if height j=0 then lane P (height i) else 0) i.2 j.2 := rfl

theorem top_cols (H : ℕ) (P : Matrix I I Z) :
    Columns (small H I) ((companion (H+1) P).submatrix (big H I) (big H I)) := by
  intro j r i
  have a := top r
  have b : height i.val ≤ ((H+1:ℕ):ℤ) := i.val.1.property.2
  change companion (H+1) P i.val j.val = 0
  rw [site_entry,if_neg (show height i.val ≠ height j.val+1 by omega),
    if_neg (show height j.val ≠ 0 by omega)]
  simp

theorem bottom_rows (h : Fits H P) : Rows (big H I) (companion (H+1) P) := by
  intro i r j
  have a := bottom r
  have b : -((H+1:ℕ):ℤ) ≤ height j := j.1.property.1
  rw [site_entry,if_neg (show height i ≠ height j+1 by omega),lane,
    if_pos (show height i ≤ 0 by omega),h.2 _ (by omega)]
  simp

end WilliamsSSE.Paper.Locality
end
