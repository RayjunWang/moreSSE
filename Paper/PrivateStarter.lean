import Paper.PrivateProducts

/-! # Length-zero paths and single-edge paths -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

namespace Weighted
variable {G : Weighted V E} {p : E → Prop}

def vertex (G : Weighted V E) (x : G.Node) : G.Trace 0 :=
  (fun _ => x,Fin.elim0)

def edge (G : Weighted V E) (a : G.Dart) : G.Trace 1 :=
  (fun i => if i.val = 0 then G.source a else G.target a,fun _ => a)

theorem vertex_live {x : G.Node} (h : G.live p x) : G.Legal p (G.vertex x) :=
  ⟨fun _ => h,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem edge_live {a : G.Dart} (h : p a.1) : G.Legal p (G.edge a) := by
  constructor
  · intro i
    change G.live p (if i.val = 0 then G.source a else G.target a)
    split
    · rw [source]
      split
      · trivial
      exact h
    rw [target]
    split
    · exact h
    trivial
  · exact fun _ => h
  · intro i
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    rfl
  intro i
  obtain rfl := Subsingleton.elim i (0 : Fin 1)
  rfl

theorem edge_of_legal {x : G.Trace 1} (h : G.Legal p x) : G.edge (x.2 0) = x := by
  apply Prod.ext
  · funext i
    fin_cases i
    · exact h.src 0
    exact h.dst 0
  funext i
  obtain rfl := Subsingleton.elim i (0 : Fin 1)
  rfl

theorem zero_ext (x y : G.Trace 0) : x = y ↔ x.1 0 = y.1 0 := by
  refine ⟨fun e => e ▸ rfl,fun e => Prod.ext ?_ ?_⟩
  · funext i
    have hi : i = (0 : Fin (0+1)) := Fin.ext (by change i.val = 0; omega)
    rw [hi]; exact e
  funext i
  exact Fin.elim0 i

def edgeKey (G : Weighted V E) : G.Dart ↪ G.Trace 1 :=
  ⟨G.edge,fun _ _ h => congrArg (fun x : G.Trace 1 => x.2 0) h⟩

end Weighted

end WilliamsSSE.Paper.Subdivision
end
