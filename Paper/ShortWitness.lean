import Paper.ShortAgreement

/-!
# A common matching with the prescribed names at a single height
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

theorem witness (e : Fin m ≃ Vertex H P) (f : Fin m' ≃ Vertex H Q)
    (x : Valid (castM P)) (y : Valid (castM Q)) (a : Model P u) (b : Model Q v)
    (c : Delay.Fits H P) (d : Delay.Fits H Q)
    (g : (reduce K).mapMatrix P = (reduce K).mapMatrix Q) (t : N < K) :
    Transport.Access (graph e) (marks e u) P u ∧ Transport.Access (graph f) (marks f v) Q v ∧
    ∃ π : Plan.Match N (graph f) (graph e),
      Matches e f π ∧
      AtHeight (graph e) (graph f) (marks e u) (marks f v) P Q u v g t π H := by
  let o := (Fintype.equivFin (Site H (Fin n))).symm
  obtain ⟨D,p⟩ := numbered o x c
  obtain ⟨F,q⟩ := numbered o y d
  obtain ⟨z,U,r,i⟩ := align e p c x a
  obtain ⟨w,V,s,j⟩ := align f q d y b
  exact ⟨z,w,_,matched p q g t i j,_,o,D,F,p,q,U,V,r,s,rfl⟩

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
