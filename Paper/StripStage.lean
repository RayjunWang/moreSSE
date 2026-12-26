import Paper.StripShort

/-! # Levels for splitting the vertices in acyclic parts -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

structure Layered (D : Diagram I A B k) extends Marks D where
  live : ∀ i, Hits (tag i)
  height : I → ℕ
  low : ∀ ⦃i⦄, ¬ Core (tag i) → height i + 2 ≤ k
  strict : ∀ ⦃i j⦄, 0 < (D.R+D.S) i j → ¬ Core (tag i) → ¬ Core (tag j) →
    height i < height j

namespace Marks
variable {D : Diagram I A B k} [DecidableEq I] (f : Marks D)

def ends (v : Subtype f.light) (d : ℕ) :=
  ∃ u, 0 < (cropped f.light (D.R+D.S)^d) u v

def rank (v : Subtype f.light) := Nat.findGreatest (f.ends v) k

theorem witness (v : Subtype f.light) : f.ends v (f.rank v) :=
  Nat.findGreatest_spec (Nat.zero_le k) (show f.ends v 0 from ⟨v,by simp⟩)

theorem small_rank (h : ∀ i, Hits (f.tag i)) (v : Subtype f.light) :
    f.rank v + 2 ≤ k := by
  obtain ⟨_,q⟩ := f.witness v
  exact f.bound_light h q

theorem increase (h : ∀ i, Hits (f.tag i)) (u v : Subtype f.light)
    (p : 0 < (D.R+D.S) u.val v.val) : f.rank u < f.rank v := by
  obtain ⟨x,q⟩ := f.witness u
  have b := f.small_rank h u
  refine Nat.le_findGreatest (P:=f.ends v) (show f.rank u+1 ≤ k by omega) ⟨x,?_⟩
  rw [pow_succ]
  exact pos_mul.mpr ⟨u,q,p⟩

def organize (h : ∀ i, Hits (f.tag i)) : Layered D where
  toMarks := f
  live := h
  height i := if b : f.light i then f.rank ⟨i,b⟩ else 0
  low := by
    intro i g
    rw [dif_pos (show f.light i from g)]
    exact f.small_rank h _
  strict := by
    intro i j e a b
    rw [dif_pos (show f.light i from a),dif_pos (show f.light j from b)]
    exact f.increase h _ _ e

end Marks

namespace Layered
variable {D : Diagram I A B k} (f : Layered D)

def doneBy (d : ℕ) (i : I) := Core (f.tag i) ∨ f.height i < d
def ready (d : ℕ) (i : I) := ¬ Both (f.tag i) ∧ f.doneBy d i
def group (d : ℕ) (i : I) := ¬ Core (f.tag i) ∧ f.height i = d

theorem group_early {i : I} (p : f.group d i) : f.ready (d+1) i :=
  ⟨thin (f.live i) p.1,.inr (Nat.lt_succ_of_le p.2.le)⟩

theorem earlier {i j : I} (e : 0 < (D.R+D.S) i j) (p : f.ready (d+1) j) :
    f.ready d i := by
  have h := f.next e
  refine ⟨fun t => p.1 (fun x => h.1 (t x)),?_⟩
  by_cases w : Core (f.tag i)
  · exact .inl w
  have z : ¬ Core (f.tag j) := fun u => w (h.shares (h.paid (f.live i) p.1 u)).1
  exact .inr ((f.strict e w z).trans_le (Nat.le_of_lt_succ (p.2.resolve_left z)))

theorem old {i : I} (p : f.ready d i) : ¬ f.group d i := by
  intro e
  exact (p.2.resolve_left e.1).ne e.2

theorem inside {i : I} (p : f.group d i) : 0 < D.level i ∧ D.level i < k :=
  f.toMarks.light_level ⟨_,p.1⟩

end Layered

end WilliamsSSE.Paper.Strip
end
