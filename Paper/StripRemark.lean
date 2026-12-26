import Paper.StripRebuild

/-! # Labels, heights and return bounds on the rebuilt diagram -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Layered
variable {D : Diagram I A B k} {f : Layered D} {c : ℕ}

namespace Patch
variable {T : Type} [Fintype T] (p : f.Patch d c T)


theorem oldR (u : f.Outside d) (j : f.Space d T) :
    p.rebuild.R (.inl u) j = p.upCol u.val j := by
  simp [rebuild,upNew,Matrix.mul_apply,carry,ite_mul]

theorem oldS (u : f.Outside d) (j : f.Space d T) :
    p.rebuild.S (.inl u) j = p.downCol u.val j := by
  simp [rebuild,downNew,Matrix.mul_apply,carry,ite_mul]

theorem link {i j} (a : 0 < (p.rebuild.R+p.rebuild.S) i j) :
    Link (f.tag (p.old i)) (f.tag (p.old j)) := by
  obtain ⟨u,x,y⟩ := p.forward a
  rw [← (p.equal_data x).1]
  exact f.next y

theorem mass : (∑ j, weight (f.tag ∘ p.old) j) ≤ cost A B k := by
  rw [Fintype.sum_sum_type]
  have z : ∀ t : T, weight (f.tag ∘ p.old) (.inr t) = 0 :=
    fun t => if_neg (p.index t).property.1
  simp only [z,sum_const_zero,add_zero]
  apply le_trans _ f.count
  have a := drop_zero (cut_val (fun i => ¬ f.group d i)) (weight f.tag) (fun _ => 1)
    (fun i h _ => by
      refine ⟨fun g => ?_,trivial⟩
      simp [weight,g.1] at h)
  simp only [mul_one] at a
  exact a.le

theorem paid_size {i j : f.Space d T} (q : Paid (f.tag (p.old i)) (f.tag (p.old j))) :
    p.rebuild.R i j ≤ cost A B k ∧ p.rebuild.S i j ≤ cost A B k := by
  by_cases e : (p.rebuild.R+p.rebuild.S) i j = 0
  · simp [Matrix.add_apply] at e
    simp [e]
  obtain ⟨a,b⟩ := (p.link (Nat.pos_of_ne_zero e)).shares q
  cases i with
  | inr t => exact False.elim ((p.index t).property.1 a)
  | inl u =>
    cases j with
    | inr t => exact False.elim ((p.index t).property.1 b)
    | inl v =>
      rw [oldR,oldS]
      exact f.small q

def mark : Layered p.rebuild where
  tag := f.tag ∘ p.old
  left := f.left
  right := f.right
  next := fun _ _ x => p.link x
  count := p.mass
  small := fun _ _ x => p.paid_size x
  live _ := f.live _
  height := f.height ∘ p.old
  low := fun _ x => f.low x
  strict := by
    intro i j e x y
    obtain ⟨u,a,b⟩ := p.forward e
    change f.height (p.old i) < f.height (p.old j)
    rw [← (p.equal_data a).2.2]
    exact f.strict b (by rw [(p.equal_data a).1];exact x) y

end Patch

end Layered

end WilliamsSSE.Paper.Strip
end
