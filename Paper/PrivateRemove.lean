import Paper.PrivateWalk

/-! # Deleting the first or the last edge -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

namespace Weighted
variable {G : Weighted V E} {p : E → Prop}

def front (G : Weighted V E) {n : ℕ} (x : G.Trace (n+1)) : G.Trace n :=
  (fun a => x.1 a.castSucc,fun a => x.2 a.castSucc)

def rear (G : Weighted V E) {n : ℕ} (x : G.Trace (n+1)) : G.Trace n :=
  (fun a => x.1 a.succ,fun a => x.2 a.succ)

theorem Legal.front {x : G.Trace (n+1)} (h : G.Legal p x) :
    G.Legal p (G.front x) where
  vertices _ := h.vertices _
  arcs _ := h.arcs _
  src _ := h.src _
  dst _ := h.dst _

theorem Legal.rear {x : G.Trace (n+1)} (h : G.Legal p x) :
    G.Legal p (G.rear x) where
  vertices _ := h.vertices _
  arcs _ := h.arcs _
  src _ := h.src _
  dst _ := h.dst _

theorem front_eq (x : G.Trace (n+1)) (hi : i < n+1) :
    G.view (G.front x) i = G.view x i := by
  rw [view,view,dif_pos hi,dif_pos (by omega)]
  rfl

theorem rear_eq (x : G.Trace (n+1)) (hi : i < n+1) :
    G.view (G.rear x) i = G.view x (1+i) := by
  rw [Nat.add_comm 1 i,view,view,dif_pos hi,dif_pos (by omega)]
  rfl

theorem Legal.first {x : G.Trace (n+1)} (h : G.Legal p x) :
    G.next (G.view x 0) (G.view (G.rear x) 0) := by
  rw [rear_eq x (by omega)]
  exact h.valid 0 (by omega)

end Weighted

end WilliamsSSE.Paper.Subdivision
end
