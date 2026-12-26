import Paper.ShortRead

/-!
# Private and companion labels agree site by site
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay WilliamsSSE.Delay WilliamsSSE.Bridge
open Williams.Rounding.Hub Williams.Subdivision WilliamsSSE.Paper.Transport
variable {H : ℕ} {o : Fin l ≃ Site H (Fin n)} {P : Matrix (Fin n) (Fin n) Z}
  {D : Mat l l} {M : Type} [AddCommGroup M] [Module Z M] {u : Fin n → M}

namespace PrivateGraph

variable {m' : ℕ} {Q : Matrix (Fin n) (Fin n) Z}
  {e : Fin m ≃ Vertex H P} {f : Fin m' ≃ Vertex H Q}

open Williams.Restriction.Truncation Williams.StationaryTriangles
variable {K N : ℕ} {F : Mat l l} {v : Fin n → M} {s : Fin n ↪ ℕ}

def marks (e : Fin m ≃ Vertex H P) (u : Fin n → M) := clock u ∘ e

theorem marks_eq (e : Fin m ≃ Vertex H P) (w : Companion o P D) (u : Fin n → M) :
    (Delay.labels H u ∘ o) ∘ (cover e w).loc = marks e u := by
  funext i
  change Delay.labels H u (o (o.symm (site (e i)))) = clock u (e i)
  rw [Equiv.apply_symm_apply,label]

def rename (o : Fin l ≃ Site H (Fin n)) [NeZero d] (x : Point d D) :
    Fin d → Site H (Fin n) × ℕ := fun i => (o (x.val i).1,(x.val i).2)

def Tracks (o : Fin l ≃ Site H (Fin n)) (e : Fin m ≃ Vertex H P)
    (z : Moves (graph e) D) : Prop :=
  ∀ (d : ℕ) [NeZero d] (x : Point d (graph e)),
    rename o ((z d).functor x) = signal x

theorem align (e : Fin m ≃ Vertex H P) (w : Companion o P D)
    (h : Delay.Fits H P) (c : Valid (castM P)) (q : Model P u) :
    Transport.Access (graph e) (marks e u) P u ∧
    ∃ z : Moves (graph e) D,
      Transport.Follows (graph e) D (marks e u) (Delay.labels H u ∘ o) z ∧ Tracks o e z := by
  have r := w.project h q c (cover e w)
  rw [marks_eq e w] at r
  obtain ⟨p,z,k,b⟩ := r
  refine ⟨p,z,k,?_⟩
  intro d _ x
  funext i
  unfold rename
  rw [b]
  change (o (o.symm (site (node x i))),key (node x i) (node x (i+1)) (rawNo x i)) = _
  rw [Equiv.apply_symm_apply]
  rfl

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
