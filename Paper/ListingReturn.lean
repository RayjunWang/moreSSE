import Paper.ListingCrop

/-! # A certificate at one cyclic component -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Listing
open Williams Williams.Components Primrec Checks
open Signed (Mat)
open Relation
variable {α β : Type} [Primcodable α] [Primcodable β]
  {N m n r k d i j : ℕ} {A : Mat m m}
  {v x y z w : List ℕ}

variable {a b c f l j₀ : α → ℕ} {P : Family a a}
  {X Y : (x : α) → SG.Vector (b x)}
  {u v₀ w₀ : α → List ℕ} {T : α → List (List ℕ)}

open Corners
open WilliamsSSE.Paper.Joint (Count)
variable {I : Type} [Fintype I] [DecidableEq I] {B : Matrix I I ℕ}

def Upper (B : Matrix I I ℕ) (k : ℕ) := ∃ n, Count B n ∧ n ≤ k

theorem Upper.rename {J : Type} [Fintype J] [DecidableEq J] (e : I ≃ J)
    {C : Matrix J J ℕ} (h : Upper (C.submatrix e e) k) : Upper C k := by
  obtain ⟨n,⟨q⟩,t⟩ := h
  exact ⟨n,⟨Joint.Classifier.move e q⟩,t⟩

theorem Small.sound (s : Small A k) : Upper A k :=
  ⟨_,Joint.prim_count s.1 le_rfl,s.2⟩

theorem small_block (s : AtBlock Small A v i k) :
    Upper (block (labels m v) i i A) k := by
  obtain ⟨_,e,q⟩ := (block_iff _ _ _ _ _).mp s
  exact q.sound.rename e

def Single (A : Mat m m) (k : ℕ) :=
  (m = 0 ∧ 1 ≤ k) ∨ ∃ z : Code, Phases (labels m z.2) A z.1 ∧
    AtBlock Small (A^z.1) z.2 0 k

theorem Single.sound (s : Single A k) : Upper A k := by
  rcases s with ⟨rfl,u⟩ | ⟨z,c,d⟩
  · exact ⟨1,Joint.empty_count inferInstance,u⟩
  obtain ⟨n,h,p⟩ := small_block d
  exact ⟨n,Joint.return_count c h,p⟩

theorem single_exact (a : Recurrent A) (u : Communicates A) :
    ∃ k, Single A k ∧ Count A k := by
  by_cases b : m=0
  · subst m
    exact ⟨1,.inl ⟨rfl,le_rfl⟩,Joint.empty_count inferInstance⟩
  obtain ⟨p,g,c,h,d⟩ := find_phases a u ⟨0,by omega⟩
  have r := c.primitive u h d
  let e := (Fintype.equivFin (Cell g 0)).symm
  refine ⟨Joint.orderAt (block g 0 0 (A^p)) (Fintype.card (Cell g 0)),?_,?_⟩
  · refine .inr ⟨(p,List.ofFn g),?_,(block_iff _ _ _ _ _).mpr ?_⟩
    · simpa only [represent] using c
    change ∃ n, ∃ e : Fin n ≃ Cell (labels m (List.ofFn g)) 0,
      Small ((block (labels m (List.ofFn g)) 0 0 (A^p)).submatrix e e) _
    rw [represent]
    exact ⟨_,e,prim_change r e,le_rfl⟩
  exact Joint.return_count c ⟨Joint.Classifier.move e
    (Joint.prim_count (prim_change r e) le_rfl).some⟩

end WilliamsSSE.Paper.Listing
end
