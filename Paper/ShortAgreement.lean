import Paper.ShortAlign
import Paper.ShortIdentify

/-!
# The induced matching preserves every name and every position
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

def Matches (e : Fin m ≃ Vertex H P) (f : Fin m' ≃ Vertex H Q)
    (π : Plan.Match N (graph f) (graph e)) : Prop :=
  ∀ (i : Fin N) (x : Exact (i.val+1) (graph f)), literal ((π i).e x).val = literal x.val

theorem Matches.unique {π σ : Plan.Match N (graph f) (graph e)}
    (p : Matches e f π) (q : Matches e f σ) : π = σ := by
  funext i
  have h : (π i).e = (σ i).e := by
    apply Equiv.ext
    intro x
    exact Subtype.ext (injective_literal ((p i x).trans (q i x).symm))
  generalize π i = p at h ⊢
  generalize σ i = q at h ⊢
  rcases p with ⟨a,_⟩
  rcases q with ⟨b,_⟩
  obtain rfl : a = b := h
  rfl

theorem matched {z : Moves (graph e) D} {w : Moves (graph f) F}
    (p : Companion o P D) (q : Companion o Q F)
    (g : (reduce K).mapMatrix P = (reduce K).mapMatrix Q) (t : N < K)
    (a : Tracks o e z) (b : Tracks o f w) :
    Matches e f (Transport.combine z w (neutralMatch p q g t)) := by
  intro i x
  let r := neutralMatch p q g t
  let y := ((r i).symm.e ((inspect N w i).e x)).val
  apply decode
  rw [← a,← b]
  change rename o ((z (i.val+1)).functor ((z (i.val+1)).functor.symm y)) = _
  rw [Equiv.apply_symm_apply]
  rfl

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
