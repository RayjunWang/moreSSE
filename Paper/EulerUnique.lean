import Paper.EulerBasis

/-! # Uniqueness and the additive Euler coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Euler
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Symbols (plus plus_mul)
open Residues Finset
variable {m n i j l : ℕ}
variable {x y z : A m}

variable {c : Fin m → ℤ} {a : Part y}

theorem begins_sum {α : Type} (s : Finset α) (f : α → Part y) (r : α → ℤ)
    (g : ∀ k ∈ s, Begins j (f k) (r k)) :
    Begins j (∑ k ∈ s, f k) (∑ k ∈ s, r k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact begins_zero _
  | @insert b s w ih =>
    rw [sum_insert w,sum_insert w]
    exact (g b (mem_insert_self _ _)).add (ih (fun k u => g k (mem_insert_of_mem u)))

theorem diagonal (y : A m) (i : Fin m) (v : ∀ k < i, c k=0) :
    Begins (i.val+1) (generate y c) (c i) := by
  let r : Fin m → ℤ := fun k => if k=i then c i else 0
  have p : (∑ k, r k)=c i := by simp [r]
  conv_rhs => rw [← p]
  apply begins_sum univ (fun k => c k • basis y k)
  intro k _
  rcases lt_trichotomy k i with h|rfl|h
  · rw [v k h,zero_smul,show r k=0 from if_neg h.ne]
    exact begins_zero _
  · rw [show r k=c k from if_pos rfl]
    simpa only [mul_one] using (basis_begin y k).smul (c k)
  · rw [show r k=0 from if_neg h.ne',zero_iff]
    exact (((basis_begin y k).deep.mono (Nat.succ_le_succ (show i.val+1 ≤ k.val from h))).smul _)

theorem preceding (i : Fin m) (g : Deep (i.val+2) (generate y c)) : c i=0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e := diagonal y i (c:=c) (fun k l => ih k l
      (g.mono (show k.val+2 ≤ i.val+2 from Nat.add_le_add_right (show k.val ≤ i.val from l.le) 2)))
    exact e.unique i.isLt (zero_iff.mpr g)

theorem bijective (y : A m) : Function.Bijective (generate y) := by
  refine ⟨?_,onto y⟩
  intro a b e
  apply sub_eq_zero.mp
  funext i
  apply preceding (y:=y)
  rw [map_sub,e,sub_self,Deep,Part.val_zero]
  exact dvd_zero _

def coord (y : A m) := (AddEquiv.ofBijective _ (bijective y)).symm

theorem represent (a : Part y) : generate y (coord y a)=a :=
  (AddEquiv.ofBijective _ (bijective y)).apply_symm_apply a

theorem coefficient (i : Fin m) {r : ℤ} (g : Begins (i.val+1) a r) :
    coord y a i=r := by
  have w (k : Fin m) (e : k < i) : coord y a k=0 := by
    apply preceding (y:=y)
    rw [represent]
    exact g.deep.mono (Nat.succ_le_succ (show k.val+1 ≤ i.val from e))
  have b := diagonal y i w
  rw [represent] at b
  exact b.unique i.isLt g

end WilliamsSSE.Paper.Euler
end
