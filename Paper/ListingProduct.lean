import Paper.ListingPhase

/-! # Upper bounds for arbitrary recurrent input matrices -/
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

def Total (A : Mat m m) (k : ℕ) : Prop :=
  ∃ z : ℕ × List ℕ × List ℕ,
    let g := labels m z.2.1
    Filtered g g A ∧ Internal g A ∧ (∀ j, g j < z.1) ∧
      (∏ i ∈ Finset.range z.1, z.2.2.getD i 0) = k ∧
      ∀ i < z.1, AtBlock Single A z.2.1 i (z.2.2.getD i 0)

theorem single_block (q : AtBlock Single A v i k) : Upper (block (labels m v) i i A) k := by
  obtain ⟨_,e,t⟩ := (block_iff _ _ _ _ _).mp q
  exact t.sound.rename e

theorem Total.sound (a : Recurrent A) (t : Total A k) : Upper A k := by
  obtain ⟨⟨m,v,u⟩,s,h,b,e,p⟩ := t
  have q (i : Fin m) := single_block (p i i.isLt)
  choose f w r using q
  refine ⟨_,Joint.product_count s h a b f w,?_⟩
  change (∏ i ∈ Finset.range m, u.getD i 0) = k at e
  rw [← e,← Fin.prod_univ_eq_prod_range (fun i => u.getD i 0)]
  exact Finset.prod_le_prod' fun i _ => r i

theorem one_exact (a : Recurrent A) (s : Filtered (labels m v) (labels m v) A)
    (h : Internal (labels m v) A) (i : ℕ) :
    ∃ k, AtBlock Single A v i k ∧ Count (block (labels m v) i i A) k := by
  let e := (Fintype.equivFin (Cell (labels m v) i)).symm
  obtain ⟨k,q,t⟩ := single_exact (rec_change (recurrent_block s a i) e)
    (comm_change (internal_block s h i) e)
  exact ⟨k,(block_iff _ _ _ _ _).mpr ⟨_,e,q⟩,⟨Joint.Classifier.move e t.some⟩⟩

theorem total_exact (a : Recurrent A) : ∃ k, Total A k ∧ Count A k := by
  let v := List.ofFn (levels A)
  let g := labels m v
  have eg : g = levels A := represent _
  have s : Filtered g g A := by rw [eg];exact levels_filtered _
  have h : Internal g A := by rw [eg];exact levels_internal _
  obtain ⟨r,b,_⟩ := width g g
  choose f w t using one_exact a s h
  let u := List.ofFn (fun i : Fin r => f i.val)
  have e (i : Fin r) : u.getD i.val 0 = f i := congrFun (represent _) i
  refine ⟨_,⟨(r,v,u),s,h,b,?_,?_⟩,Joint.product_count s h a b (fun i => f i) (fun i => t i)⟩
  · change (∏ i ∈ Finset.range r, u.getD i 0) = _
    rw [← Fin.prod_univ_eq_prod_range (fun i => u.getD i 0)]
    exact Finset.prod_congr rfl fun i _ => e i
  · intro i hi
    change AtBlock Single A v i (u.getD i 0)
    rw [e ⟨i,hi⟩]
    exact w i

end WilliamsSSE.Paper.Listing
end
