import Paper.PrivateLists

/-! # Incidence records for extension and deletion of a unit step -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

namespace Names
variable {G : Weighted V E} {p : E → Prop} {A : Names G n}

def appendEdge (A : Names G n) (p : E → Prop) (i j : ℕ) : Prop :=
  ∃ x, G.Legal p x ∧ A.left (G.front x) = i ∧ A.right x = j

def deleteEdge (A : Names G n) (p : E → Prop) (i j : ℕ) : Prop :=
  ∃ x, G.Legal p x ∧ A.right x = i ∧ A.left (G.rear x) = j

def graph (A : Names G n) (p : E → Prop) : Network := fun i j =>
  if A.appendEdge p i j then [0] else if A.deleteEdge p i j then [1] else []

theorem out (A : Names G n) (p : E → Prop) (x : G.Trace n) (y : G.Trace (n+1)) :
    A.graph p (A.left x) (A.right y) =
      if G.Legal p y ∧ G.front y = x then [0] else [] := by
  have a : A.appendEdge p (A.left x) (A.right y) ↔ G.Legal p y ∧ G.front y = x := by
    constructor
    · rintro ⟨z,u,e,f⟩
      obtain rfl := A.right.injective f
      exact ⟨u,A.left.injective e⟩
    exact fun h => ⟨y,h.1,congrArg A.left h.2,rfl⟩
  have b : ¬A.deleteEdge p (A.left x) (A.right y) := by
    rintro ⟨z,_,e,_⟩
    exact A.apart x z e.symm
  simp only [graph,a,if_neg b]

theorem back (A : Names G n) (p : E → Prop) (y : G.Trace (n+1)) (x : G.Trace n) :
    A.graph p (A.right y) (A.left x) =
      if G.Legal p y ∧ G.rear y = x then [1] else [] := by
  have a : ¬A.appendEdge p (A.right y) (A.left x) := by
    rintro ⟨z,_,e,_⟩
    exact A.apart _ y e
  have b : A.deleteEdge p (A.right y) (A.left x) ↔ G.Legal p y ∧ G.rear y = x := by
    constructor
    · rintro ⟨z,u,e,f⟩
      obtain rfl := A.right.injective e
      exact ⟨u,A.left.injective f⟩
    exact fun h => ⟨y,h.1,rfl,congrArg A.left h.2⟩
  simp only [graph,b,if_neg a]

theorem left_left (A : Names G n) (p : E → Prop) (x y : G.Trace n) :
    A.graph p (A.left x) (A.left y) = [] := by
  unfold graph
  rw [if_neg,if_neg]
  · rintro ⟨z,_,h,_⟩
    exact A.apart _ _ h.symm
  rintro ⟨z,_,_,h⟩
  exact A.apart _ _ h.symm

theorem right_right (A : Names G n) (p : E → Prop) (x y : G.Trace (n+1)) :
    A.graph p (A.right x) (A.right y) = [] := by
  unfold graph
  rw [if_neg,if_neg]
  · rintro ⟨z,_,_,h⟩
    exact A.apart _ _ h
  rintro ⟨z,_,h,_⟩
  exact A.apart _ _ h

end Names

end WilliamsSSE.Paper.Subdivision
end
