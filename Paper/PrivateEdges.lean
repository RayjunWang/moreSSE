import SSE

/-! # Unit subdivisions with distinct private vertices for each weighted edge -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

/-- The travel time on edge e is delay e + 1. Two edges with the same
ends and duration need not have the same name. -/
structure Weighted (V E : Type) where
  tail : E → V
  head : E → V
  delay : E → ℕ

namespace Weighted
variable {G : Weighted V E}

def short (G : Weighted V E) (K : ℕ) (e : E) := G.delay e + 1 < K

/-- The point inl none is used only to fill unused catalogue indices. -/
abbrev Node (G : Weighted V E) := Option V ⊕ ((e : E) × Fin (G.delay e))

abbrev Dart (G : Weighted V E) := (e : E) × Fin (G.delay e + 1)

def source (G : Weighted V E) (c : G.Dart) : G.Node :=
  if h : c.2.val = 0 then .inl (some (G.tail c.1))
  else .inr ⟨c.1,⟨c.2.val - 1, by have := c.2.isLt; omega⟩⟩

def target (G : Weighted V E) (c : G.Dart) : G.Node :=
  if h : c.2.val < G.delay c.1 then .inr ⟨c.1,⟨c.2.val,h⟩⟩
  else .inl (some (G.head c.1))

def next (G : Weighted V E) (x y : G.Node) : Prop :=
  ∃ c : G.Dart, G.source c = x ∧ G.target c = y

def live (G : Weighted V E) (p : E → Prop) : G.Node → Prop
  | .inl none => False
  | .inl (some _) => True
  | .inr c => p c.1

def retained (G : Weighted V E) (K : ℕ) : G.Node → Prop
  | .inl _ => True
  | .inr c => G.short K c.1

theorem live_mono {p q : E → Prop} (h : ∀ e, p e → q e) {x : G.Node}
    (a : G.live p x) : G.live q x := by
  rcases x with (x|z)
  · cases x <;> exact a
  exact h z.1 a

theorem live_retained {p : E → Prop} {x : G.Node} (a : G.live p x) :
    G.retained K x ↔ G.live (G.short K) x := by
  rcases x with (x|z)
  · cases x
    · exact False.elim a
    · exact Iff.rfl
  exact Iff.rfl

theorem short_of_ends (hK : 2 ≤ K) (c : G.Dart)
    (u : G.retained K (G.source c)) (v : G.retained K (G.target c)) :
    G.short K c.1 := by
  rw [source] at u
  rw [target] at v
  split at u
  · split at v
    · exact v
    · unfold short
      omega
  exact u

end Weighted

end WilliamsSSE.Paper.Subdivision
end
