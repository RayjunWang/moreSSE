import Paper.ShortValue
import Paper.ShortCutoff

/-!
# Matching the common short edges without an assumed path or a supplied height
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

/-- The same statement works for every simultaneous enumeration of the
two private subdivisions. Agreement only concerns lengths below K. -/
theorem common (x : Valid (castM P)) (y : Valid (castM Q))
    (a : Model P u) (b : Model Q v) (w : Agree P Q K)
    (t : N < K) (h : 0 < N) (j : Bridge.Lifts s N P Q u v) :
    ∃ H, Delay.Fits H P ∧ Delay.Fits H Q ∧
    ∀ {m m' : ℕ} (e : Fin m ≃ Vertex H P) (f : Fin m' ≃ Vertex H Q),
    ∃ (p : Transport.Access (graph e) (marks e u) P u)
      (q : Transport.Access (graph f) (marks f v) Q v)
      (π : Plan.Match N (graph f) (graph e)),
      Matches e f π ∧ (∀ σ, Matches e f σ → σ = π) ∧
      Locality.comparisonValue h j =
        Obstruction.delta h (Locality.stationary q.start p.start) π ∧
      (QuotientAddGroup.mk (Locality.comparisonValue h j) :
        Obstruction.Values h (graph f)) =
        Obstruction.omegaClass h (Locality.stationary q.start p.start) := by
  obtain ⟨i,z⟩ := Delay.fits (P := P) (augmentation x)
  obtain ⟨l,r⟩ := Delay.fits (P := Q) (augmentation y)
  have c := z.mono (le_max_left i l)
  have d := r.mono (le_max_right i l)
  refine ⟨_,c,d,?_⟩
  intro m m' e f
  obtain ⟨p,q,⟨π,k,o⟩,u⟩ := comparison e f x y a b c d ((agrees x y).mp w) t h
  exact ⟨p,q,π,k,o,(u j).1 π k,(u j).2⟩

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
