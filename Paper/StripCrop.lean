import Paper.StripMarks

/-! # Passing to vertices that lie on a path between boundary levels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}


def cropped (p : I → Prop) (X : Rect I I) : Rect (Subtype p) (Subtype p) :=
  X.submatrix Subtype.val Subtype.val

def Consistent (t : I → Tag) (X : Rect I I) : Prop :=
  ∀ ⦃i j⦄, 0 < X i j → Link (t i) (t j)

def Convex (t : I → Tag) (p : I → Prop) : Prop :=
  ∀ ⦃i j k⦄, p i → p k → Link (t i) (t j) → Link (t j) (t k) → p j

variable {p : I → Prop} {X Y : Rect I I} {t : I → Tag}

omit [Fintype I] in
theorem visible (t : I → Tag) : Convex t (fun i => Hits (t i)) := by
  intro i j k f g a b
  obtain ⟨u,x⟩ := f.1
  obtain ⟨v,y⟩ := g.2
  exact ⟨⟨u,a.1 x⟩,⟨v,b.2 y⟩⟩

omit [Fintype I] in
theorem cut_val (p : I → Prop) : Cut p (fun _ => True) (Subtype.val : Subtype p → I) :=
  ⟨Subtype.val_injective,fun i => ⟨i.property,trivial⟩,fun i h _ => ⟨⟨i,h⟩,rfl⟩⟩

theorem Consistent.mul (h : Consistent t X) (g : Consistent t Y) : Consistent t (X*Y) := by
  intro i j z
  obtain ⟨a,b,c⟩ := pos_mul.mp z
  exact (h b).trans (g c)

theorem Consistent.pow [DecidableEq I] (h : Consistent t X) (d : ℕ) :
    Consistent t (X^d) := by
  induction d with
  | zero =>
    rw [pow_zero]
    intro i j v
    by_cases e : i = j
    · subst j;exact ⟨Set.Subset.rfl,Set.Subset.rfl⟩
    simp [e] at v
  | succ d ih => rw [pow_succ];exact ih.mul h

theorem Convex.mul (c : Convex t p) (f : Consistent t X) (g : Consistent t Y) :
    cropped p X * cropped p Y = cropped p (X*Y) := by
  ext i j
  exact drop_zero (cut_val p) (fun a => X i.val a) (fun a => Y a j.val)
    (fun _ x y => ⟨c i.property j.property (f x) (g y),trivial⟩)

theorem Convex.pow [DecidableEq I] [DecidableEq (Subtype p)] (c : Convex t p)
    (f : Consistent t X) (d : ℕ) : (cropped p X)^d = cropped p (X^d) := by
  induction d with
  | zero =>
    rw [pow_zero,pow_zero]
    ext i j
    simp [cropped,Matrix.one_apply,Subtype.ext_iff]
  | succ d ih =>
    rw [pow_succ,pow_succ,ih,c.mul (f.pow d) f]

omit [Fintype I] in
theorem crop_support {e : Fin m → I} (a : ∀ j, p (e j)) (A : Mat m m) :
    supported (fun j => (⟨e j,a j⟩ : Subtype p)) A = cropped p (supported e A) := by
  ext i j
  simp [supported,cropped,inc,Matrix.mul_apply,Subtype.ext_iff]

namespace Marks
variable {D : Diagram I A B k} (h : Marks D)

def active (i : I) := Hits (h.tag i)

theorem keep : Convex h.tag h.active := visible h.tag

theorem up : Consistent h.tag D.R := by
  intro i j p
  exact h.next ((show 0 < D.R i j from p).trans_le (Nat.le_add_right _ _))

theorem down : Consistent h.tag D.S := by
  intro i j p
  exact h.next ((show 0 < D.S i j from p).trans_le (Nat.le_add_left _ _))

end Marks

end WilliamsSSE.Paper.Strip
end
