import Paper.StripMeasure

/-! # Which arrows have an endpoint return? -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}


abbrev Tag := Set Bool × Set Bool

def Hits (t : Tag) : Prop := t.1.Nonempty ∧ t.2.Nonempty
def Both (t : Tag) : Prop := ∀ a : Bool, a ∈ t.1
def Link (s t : Tag) : Prop := s.1 ⊆ t.1 ∧ t.2 ⊆ s.2
def Paid (s t : Tag) : Prop := ∃ b, b ∈ s.1 ∧ b ∈ t.2
abbrev Core (t : Tag) := Paid t t

theorem core_hits {s : Tag} (p : Core s) : Hits s := by
  obtain ⟨b,x,y⟩ := p
  exact ⟨⟨b,x⟩,⟨b,y⟩⟩

theorem Link.trans {a b c : Tag} (p : Link a b) (q : Link b c) : Link a c :=
  ⟨p.1.trans q.1,q.2.trans p.2⟩

theorem Link.shares {a b : Tag} (p : Link a b) (h : Paid a b) : Core a ∧ Core b := by
  obtain ⟨x,g,k⟩ := h
  exact ⟨⟨x,g,p.2 k⟩,⟨x,p.1 g,k⟩⟩

theorem two_sides {a b : Bool} {s : Set Bool} (x : a ∈ s) (y : b ∈ s) (n : a ≠ b) :
    ∀ i : Bool, i ∈ s := by
  rintro (_|_) <;> cases a <;> cases b <;> simp_all

theorem Link.paid {s t : Tag} (p : Link s t) (h : Hits s)
    (n : ¬ Both t) (y : Core t) : Paid s t := by
  obtain ⟨b,x⟩ := h.1
  obtain ⟨a,u,v⟩ := y
  have e : b = a := Classical.byContradiction fun q => n (two_sides (p.1 x) u q)
  exact ⟨b,x,e.symm ▸ v⟩

theorem Link.supply {s t : Tag} (_p : Link s t) (h : Hits t)
    (x : Both s) : Paid s t := by
  obtain ⟨b,y⟩ := h.2
  exact ⟨b,x b,y⟩

theorem thin {s : Tag} (h : Hits s) (t : ¬ Core s) : ¬ Both s :=
  fun p => t ((show Link s s from ⟨Set.Subset.rfl,Set.Subset.rfl⟩).supply h p)

theorem between {s t u : Tag} (hs : Hits s) (nz : ¬ Core s) (hu : Hits u) (z : ¬ Core u)
    (p : Link s t) (q : Link t u) : ¬ Core t := by
  obtain ⟨x,hx⟩ := hs.1
  rintro ⟨b,g,h⟩
  have e : x = b := Classical.byContradiction fun n =>
    thin hu z (two_sides (q.1 (p.1 hx)) (q.1 g) n)
  exact nz ⟨x,hx,p.2 (e.symm ▸ h)⟩

end WilliamsSSE.Paper.Strip
end
