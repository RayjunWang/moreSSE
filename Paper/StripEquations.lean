import Paper.StripSize

/-! # Equations on the incoming columns of a single layer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Layered
variable {D : Diagram I A B k} (f : Layered D) {c : ℕ}


abbrev Col (d : ℕ) := f.Row d ⊕ f.Row d

def rowEquation (x : f.Row d) : f.Col d → ℤ :=
  Sum.elim (fun u => -(D.S x.val u.val : ℤ)) (fun u => D.R x.val u.val)

def equations (d : ℕ) := univ.image (f.rowEquation (d:=d))

def pair (v : f.Batch d) : f.Col d → ℕ :=
  Sum.elim (fun u => D.R u.val v.val) (fun u => D.S u.val v.val)

theorem entry (x : f.Row d) (y : f.Col d → ℕ) :
    Cone.value (f.rowEquation x) y = 0 ↔
      (∑ u : f.Row d, D.R x.val u.val * y (.inr u)) =
        ∑ u : f.Row d, D.S x.val u.val * y (.inl u) := by
  simp only [Cone.value,Fintype.sum_sum_type,rowEquation,Sum.elim_inl,Sum.elim_inr,
    neg_mul,sum_neg_distrib]
  rw [neg_add_eq_zero,eq_comm]
  norm_cast

theorem before {i : I} {v : f.Batch d} (p : 0 < D.R i v.val ∨ 0 < D.S i v.val) :
    f.ready d i := by
  apply f.earlier _ (f.group_early v.property)
  simp only [Matrix.add_apply]; omega

theorem at_group (i : I) (v : f.Batch d) : (D.R*D.S) i v.val = (D.S*D.R) i v.val := by
  have q := congrArg (fun X => X i v.val) D.balance
  have x : supported D.right B i v.val = 0 := by
    by_contra e
    obtain ⟨j,b⟩ := (support_entry D.right B (Nat.pos_of_ne_zero e)).2
    exact v.property.1 (b ▸ f.right j)
  have y : supported D.left A i v.val = 0 := by
    by_contra e
    obtain ⟨j,b⟩ := (support_entry D.left A (Nat.pos_of_ne_zero e)).2
    exact v.property.1 (b ▸ f.left j)
  simpa only [Matrix.add_apply,x,y,add_zero] using q

theorem pair_solves (v : f.Batch d) : Cone.solves (f.equations d) (f.pair v) := by
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  rw [entry]
  have a := drop_zero (cut_val (f.ready d)) (D.R i.val) (fun j => D.S j v.val)
    (fun _ _ e => ⟨f.before (v:=v) (.inr e),trivial⟩)
  have b := drop_zero (cut_val (f.ready d)) (D.S i.val) (fun j => D.R j v.val)
    (fun _ _ e => ⟨f.before (v:=v) (.inl e),trivial⟩)
  exact a.trans ((f.at_group _ v).trans b.symm)

abbrev Generator (d c : ℕ) := Cone.Piece (Cone.solves (f.equations d)) (columnCap c)

theorem col_size (h : f.Upper d c) : Fintype.card (f.Col d) ≤ 2*c := by
  rw [Fintype.card_sum,two_mul]
  exact Nat.add_le_add (f.ready_le h) (f.ready_le h)

theorem expansion (h : f.Upper d c) (v : f.Batch d) :
    Cone.Made (Cone.solves (f.equations d)) (Cone.cap (2*c) c c) (f.pair v) := by
  have z : (f.equations d).card ≤ c :=
    card_image_le.trans (by rw [card_univ];exact f.ready_le h)
  have p : ∀ w ∈ f.equations d, Cone.Bound w c := by
    intro w hw j
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    cases j with
    | inl u =>
      simp only [rowEquation,Sum.elim_inl,abs_neg,Int.abs_natCast]
      exact_mod_cast (h.size (i:=x.val) u.property).2
    | inr u =>
      simp only [rowEquation,Sum.elim_inr,Int.abs_natCast]
      exact_mod_cast (h.size (i:=x.val) u.property).1
  exact Cone.bounded (f.equations d) z p (f.col_size h) (f.pair_solves v)

end Layered

end WilliamsSSE.Paper.Strip
end
