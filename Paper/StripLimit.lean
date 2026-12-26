import Paper.StripAdvance
import Paper.StripEnds
import Paper.StripExact

/-! # A computable size bound with only triangular unbounded entries -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}


def schedule (A : Mat m m) (B : Mat n n) (k : ℕ) : ℕ → ℕ
  | 0 => cost A B k
  | d+1 => Layered.enlarge k (schedule A B k d)

def ceiling (A : Mat m m) (B : Mat n n) (k : ℕ) := schedule A B k k

def Cross (f : I → Prop) (i j : I) := ¬ f i ∧ f j
def Ordered (f : I → Prop) (X : Rect I I) := ∀ ⦃i j⦄, 0 < X i j → f i → f j

structure Limited (D : Diagram I A B k) (c : ℕ) where
  flag : I → Prop
  order : Fintype.card I ≤ c
  up : Ordered flag D.R
  down : Ordered flag D.S
  fixed : ∀ i j, ¬ Cross flag i j → D.R i j ≤ c ∧ D.S i j ≤ c

namespace Layered
variable {D : Diagram I A B k} (f : Layered D) {c : ℕ}

theorem all_done (i : I) : f.doneBy k i := by
  by_cases a : Core (f.tag i)
  · exact .inl a
  have := f.low a
  exact .inr (by omega)

theorem complete_size (h : f.Upper k c) : Fintype.card I ≤ c := by
  have q := h.count
  simpa [Fintype.card_subtype,f.all_done] using q

def limit (h : f.Upper k c) : Limited D c where
  flag := Both ∘ f.tag
  order := f.complete_size h
  up := by
    intro i j p u b
    have x : 0 < (D.R+D.S) i j := Nat.add_pos_left p _
    exact (f.next x).1 (u b)
  down := by
    intro i j p u b
    have x : 0 < (D.R+D.S) i j := Nat.add_pos_right _ p
    exact (f.next x).1 (u b)
  fixed := by
    intro i j g
    by_cases b : Both (f.tag j)
    · have u : Both (f.tag i) := Classical.byContradiction fun x => g ⟨x,b⟩
      obtain ⟨a,r⟩ := (f.live j).2
      have q := f.small (i:=i) (j:=j) ⟨a,u a,r⟩
      exact ⟨q.1.trans h.cost_le,q.2.trans h.cost_le⟩
    exact h.size ⟨b,f.all_done _⟩

include f in
theorem run [DecidableEq I] (d : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (E : Diagram J A B k) (g : Layered E),
        E.front = D.front ∧ E.rear = D.rear ∧ g.Upper d (schedule A B k d) := by
  induction d with
  | zero => exact ⟨I,inferInstance,inferInstance,D,f,rfl,rfl,f.start⟩
  | succ d ih =>
    obtain ⟨J,_,_,E,g,u,v,h⟩ := ih
    obtain ⟨T,_,⟨p⟩⟩ := g.patch_exists h
    exact ⟨_,inferInstance,inferInstance,p.rebuild,p.mark,p.keeps_front.trans u,
      p.keeps_rear.trans v,p.go h⟩

end Layered

theorem limited (p : Products A B k U V) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (D : Diagram I A B k),
      D.front = U ∧ D.rear = V ∧ Nonempty (Limited D (ceiling A B k)) := by
  obtain ⟨I,_,_,D,x,y⟩ := diagrams p
  let f := D.marks
  obtain ⟨J,_,_,E,g,u,v,h⟩ := (f.retained.organize f.active_all).run k
  exact ⟨J,inferInstance,inferInstance,E,u.trans (f.trim_front.trans x),
    v.trans (f.trim_rear.trans y),⟨g.limit h⟩⟩

end WilliamsSSE.Paper.Strip
end
