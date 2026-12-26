import Paper.StripTrim

/-! # Length of paths missing a common boundary -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

variable [DecidableEq I] {u : I → ℕ} {X Y : Rect I I} {i j : I}

theorem Up.power (h : Up u X) (a : 0 < (X^d) i j) : u j = u i + d := by
  induction d generalizing j with
  | zero =>
    by_cases e : i = j
    · rw [e,add_zero]
    simp [e] at a
  | succ d ih =>
    rw [pow_succ] at a
    obtain ⟨_,p,q⟩ := pos_mul.mp a
    rw [h q,ih p,add_assoc]

theorem Down.power (h : Down u Y) (a : 0 < (Y^d) i j) : u i = u j + d := by
  have b : Up u Yᵀ := fun _ _ p => h p
  apply b.power (i:=j) (j:=i)
  rw [← transpose_pow]
  exact a

theorem reorder (c : Commute X Y) (h : 0 < ((X+Y)^d) i j) :
    ∃ a b, a+b = d ∧ 0 < (X^a * Y^b) i j := by
  induction d generalizing i with
  | zero =>
    refine ⟨0,0,rfl,?_⟩
    simpa only [pow_zero,Matrix.one_mul] using h
  | succ d ih =>
    rw [pow_succ'] at h
    obtain ⟨v,p,q⟩ := pos_mul.mp h
    obtain ⟨a,b,r,w⟩ := ih q
    rw [Matrix.add_apply] at p
    by_cases hx : 0 < X i v
    · refine ⟨a+1,b,by omega,?_⟩
      rw [pow_succ',Matrix.mul_assoc]
      exact pos_mul.mpr ⟨v,hx,w⟩
    refine ⟨a,b+1,by omega,?_⟩
    rw [pow_succ',← Matrix.mul_assoc,(c.pow_left a).eq,Matrix.mul_assoc]
    exact pos_mul.mpr ⟨v,by omega,w⟩

theorem short_route (x : Up u X) (y : Down u Y) (c : Commute X Y)
    (a : ∀ i, 0 < u i) (b : ∀ i, u i < k) (h : 0 < ((X+Y)^d) i j) :
    d+2 ≤ k := by
  obtain ⟨p,q,r,w⟩ := reorder c h
  have s := w
  rw [((c.pow_left p).pow_right q).eq] at s
  obtain ⟨v,hv,_⟩ := pos_mul.mp w
  obtain ⟨t,ht,_⟩ := pos_mul.mp s
  have := x.power hv
  have := y.power ht
  have := a t
  have := b v
  omega

namespace Marks
variable {D : Diagram I A B k} (f : Marks D)

def light (i : I) : Prop := ¬ Core (f.tag i)

omit [DecidableEq I] in
theorem light_level (i : Subtype f.light) : 0 < D.level i ∧ D.level i < k := by
  constructor
  · apply Nat.pos_of_ne_zero
    intro e
    obtain ⟨j,a⟩ := D.lo.onto _ e
    exact i.property (a ▸ f.left j)
  · apply lt_of_le_of_ne (D.bound _)
    intro e
    obtain ⟨j,a⟩ := D.hi.onto _ e
    exact i.property (a ▸ f.right j)

omit [DecidableEq I] in
theorem light_commute (h : ∀ i, Hits (f.tag i)) :
    Commute (cropped f.light D.R) (cropped f.light D.S) := by
  have w : Convex f.tag f.light := fun i _ j a b p q => between (h i) a (h j) b p q
  change _ * _ = _ * _
  rw [w.mul f.up f.down,w.mul f.down f.up]
  ext i j
  exact D.middle (f.light_level i).1 (f.light_level i).2 _

theorem bound_light (h : ∀ i, Hits (f.tag i)) {x y : Subtype f.light}
    (w : 0 < (cropped f.light (D.R+D.S)^d) x y) : d+2 ≤ k := by
  apply short_route (u:=fun i : Subtype f.light => D.level i)
    (X:=cropped f.light D.R) (Y:=cropped f.light D.S)
    _ _ (f.light_commute h) (fun i => (f.light_level i).1) (fun i => (f.light_level i).2)
    (i:=x) (j:=y) w
  · exact fun i j p => D.up (i:=i.val) (j:=j.val) p
  · exact fun i j p => D.down (i:=i.val) (j:=j.val) p

end Marks

end WilliamsSSE.Paper.Strip
end
