import Paper.StripUseful

/-! # Replacing all columns in a layer with one finite family -/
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

variable (a : f.Batch d → f.Generator d c → ℕ)


theorem with_pick (X : Rect I I) (e : f.Row d → f.Col d) (i : I) (t : f.Useful a) :
    (X * f.pick a e) i t = ∑ u : f.Row d, X i u.val * Cone.read t.val.2 (e u) := by
  rw [Matrix.mul_apply,← drop_zero (cut_val (f.ready d)) (X i) (fun j => f.pick a e j t)
    (fun j _ p => by
      refine ⟨?_,trivial⟩
      by_contra h
      simp [pick,h] at p)]
  exact sum_congr rfl fun u _ => by simp [pick,u.property]

theorem pick_balance : D.R * f.pick a Sum.inr = D.S * f.pick a Sum.inl := by
  ext i t
  rw [with_pick,with_pick]
  by_cases h : f.ready d i
  · let u : f.Row d := ⟨i,h⟩
    exact (f.entry u _).mp ((Cone.ok t.val.2) _ (mem_image_of_mem (f.rowEquation (d:=d))
      (mem_univ u)))
  have z (u : f.Row d) : D.R i u.val = 0 ∧ D.S i u.val = 0 := by
    have p : (D.R+D.S) i u.val = 0 :=
      Nat.eq_zero_of_not_pos (fun w => h (f.earlier w (f.grow u.property)))
    simpa using p
  simp [(fun u => (z u).1),(fun u => (z u).2)]

theorem combine (h : ∀ v, Cone.mix Cone.read (a v) = f.pair v)
    (e : f.Row d → f.Col d) (u : f.Row d) (v : f.Batch d) :
    (f.pick a e * f.howMany a) u.val v.val = f.pair v (e u) := by
  rw [Matrix.mul_apply]
  simp only [pick,of_apply,dif_pos u.property]
  exact (f.take_sum a (fun j => Cone.read j (e u)) v).trans (congrFun (h v) (e u))

theorem preserve (h : ∀ v, Cone.mix Cone.read (a v) = f.pair v)
    (i : I) (v : f.Batch d) :
    (f.pick a Sum.inl * f.howMany a) i v.val = D.R i v.val ∧
    (f.pick a Sum.inr * f.howMany a) i v.val = D.S i v.val := by
  by_cases b : f.ready d i
  · exact ⟨f.combine a h Sum.inl ⟨i,b⟩ v,f.combine a h Sum.inr ⟨i,b⟩ v⟩
  have p : D.R i v.val = 0 :=
    Nat.eq_zero_of_not_pos (fun e => b (f.before (v:=v) (.inl e)))
  have q : D.S i v.val = 0 :=
    Nat.eq_zero_of_not_pos (fun e => b (f.before (v:=v) (.inr e)))
  simp [Matrix.mul_apply,pick,b,p,q]

theorem patch_exists (u : f.Upper d c) :
    ∃ T : Type, ∃ _ : Fintype T, Nonempty (f.Patch d c T) := by
  have gen (v : f.Batch d) : Cone.Made (Cone.solves (f.equations d)) (columnCap c) (f.pair v) :=
    f.expansion u v
  let a : f.Batch d → f.Generator d c → ℕ := fun v => (gen v).decompose.choose
  have h (v : f.Batch d) : Cone.mix Cone.read (a v) = f.pair v :=
    (gen v).decompose.choose_spec
  refine ⟨f.Useful a,inferInstance,⟨{
    index := f.sample a
    bound := f.bound_used a u
    coeff := f.howMany a
    matched := ?_
    top := f.pick a Sum.inl
    bot := f.pick a Sum.inr
    small := fun i t => ⟨f.pick_bound a _ i t,f.pick_bound a _ i t⟩
    front := ?_
    rear := ?_
    equal := f.pick_balance a
    restores := fun i j g => f.preserve a h i ⟨j,g⟩
  }⟩⟩
  · intro t i p
    have z := f.take_pos a (u:=t.val) (i:=i) p
    exact ⟨z.1,z.2.1.trans (f.sample_key a t).symm⟩
  · intro i t p
    rw [← (f.preserve a h i (f.sample a t)).1]
    apply pos_mul.mpr
    refine ⟨t,p,?_⟩
    simp only [howMany,of_apply,takePart,dif_pos (f.sample a t).property,
      if_pos (f.sample_key a t)]
    exact f.sample_pos a t
  · intro i t p
    rw [← (f.preserve a h i (f.sample a t)).2]
    apply pos_mul.mpr
    refine ⟨t,p,?_⟩
    simp only [howMany,of_apply,takePart,dif_pos (f.sample a t).property,
      if_pos (f.sample_key a t)]
    exact f.sample_pos a t

end Layered

end WilliamsSSE.Paper.Strip
end
