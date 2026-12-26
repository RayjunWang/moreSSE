import Paper.PrivateDistances

/-! # A finite path keeps the names of its unit edges -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

namespace Weighted
variable {G : Weighted V E} {p q : E → Prop}

/-- A length-zero path still has one vertex. -/
abbrev Trace (G : Weighted V E) (n : ℕ) :=
  (Fin (n+1) → G.Node) × (Fin n → G.Dart)

structure Legal (G : Weighted V E) (p : E → Prop) {n : ℕ} (x : G.Trace n) : Prop where
  vertices : ∀ a, G.live p (x.1 a)
  arcs : ∀ a, p (x.2 a).1
  src : ∀ a, G.source (x.2 a) = x.1 a.castSucc
  dst : ∀ a, G.target (x.2 a) = x.1 a.succ

def view (G : Weighted V E) {n : ℕ} (x : G.Trace n) (i : ℕ) : G.Node :=
  if h : i < n+1 then x.1 ⟨i,h⟩ else .inl none

theorem view_at (x : G.Trace n) (a : Fin (n+1)) : G.view x a.val = x.1 a :=
  dif_pos a.isLt

theorem Legal.mono {x : G.Trace n} (v : G.Legal p x) (h : ∀ e, p e → q e) :
    G.Legal q x :=
  ⟨fun a => live_mono h (v.vertices a),fun a => h _ (v.arcs a),v.src,v.dst⟩

theorem Legal.retains {x : G.Trace n} (v : G.Legal p x) (hK : 2 ≤ K) :
    (∀ i < n+1, G.retained K (G.view x i)) ↔ G.Legal (G.short K) x := by
  constructor
  · intro h
    have all : ∀ a, G.retained K (x.1 a) := fun a => by
      rw [← view_at x a]
      exact h _ a.isLt
    refine ⟨fun a => (live_retained (v.vertices a)).mp (all a),?_,v.src,v.dst⟩
    intro a
    apply short_of_ends hK (x.2 a)
    · rw [v.src]; exact all _
    rw [v.dst]
    exact all _
  rintro y i hi
  rw [view,dif_pos hi]
  exact (live_retained (v.vertices _)).mpr (y.vertices _)

theorem Legal.valid {x : G.Trace n} (v : G.Legal p x) :
    Valid G.next (n+1) (G.view x) := by
  intro i hi
  have h : i < n+1 := by omega
  rw [view,view,dif_pos h,dif_pos hi]
  exact ⟨x.2 ⟨i,by omega⟩,v.src _,v.dst _⟩

end Weighted

end WilliamsSSE.Paper.Subdivision
end
