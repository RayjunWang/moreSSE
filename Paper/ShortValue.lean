import Paper.ShortWitness
import Paper.ShortPeriodLength

/-!
# The common-short-edge lemma before and after the quotient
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

/-- The graph uses a separate chain for each numbered weighted edge.
The matching is specified by the full names, down to the private time. -/
theorem comparison (e : Fin m ≃ Vertex H P) (f : Fin m' ≃ Vertex H Q)
    (x : Valid (castM P)) (y : Valid (castM Q)) (a : Model P u) (b : Model Q v)
    (c : Delay.Fits H P) (d : Delay.Fits H Q)
    (g : (reduce K).mapMatrix P = (reduce K).mapMatrix Q) (t : N < K) (h : 0 < N) :
    ∃ (p : Transport.Access (graph e) (marks e u) P u)
      (q : Transport.Access (graph f) (marks f v) Q v),
    (∃! π : Plan.Match N (graph f) (graph e), Matches e f π) ∧
    ∀ {s : Fin n ↪ ℕ} (j : Bridge.Lifts s N P Q u v),
      (∀ π : Plan.Match N (graph f) (graph e), Matches e f π →
        Locality.comparisonValue h j =
          Obstruction.delta h (Locality.stationary q.start p.start) π) ∧
      (QuotientAddGroup.mk (Locality.comparisonValue h j) :
        Obstruction.Values h (graph f)) =
        Obstruction.omegaClass h (Locality.stationary q.start p.start) := by
  obtain ⟨p,q,π,i,l⟩ := witness e f x y a b c d g t
  refine ⟨p,q,⟨π,i,fun _ w => w.unique i⟩,?_⟩
  intro s j
  refine ⟨?_,Locality.quotient h p q g t j⟩
  intro σ w
  rw [w.unique i]
  exact Locality.single_height h p q c d l j

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
