import Paper.ShortIncoming

/-!
# Edge multiplicities and numbers on the intermediate graph
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {t : ℕ} {C : Mat l l} {r : Fin l → ℕ}
variable (a : Cover A C r t) (v : Layer a.loc r t n)

namespace Cover

def compressed : Mat n n := Matrix.of fun i j =>
  if h : r (v.p i) ≤ t+1 then C (v.p i) (v.p j)
  else a.middle v (v.old i (by omega)) j

def number (i j : Fin n) (u : ℕ) :=
  if h : r (v.p i) ≤ t+1 then u else a.ticket v (v.old i (by omega)) j u

def localKey (i : Fin m) (j : Fin n) (u : ℕ) :=
  if r (v.p (v.g i)) ≤ t+1 then a.ticket v i j u else u

theorem small (i j : Fin n) (h : r (v.p i) ≤ t+1) :
    a.compressed v i j = C (v.p i) (v.p j) ∧ ∀ u, a.number v i j u = u :=
  ⟨dif_pos h,fun _ => dif_pos h⟩

theorem large (i j : Fin n) (h : ¬ r (v.p i) ≤ t+1) :
    a.compressed v i j = a.middle v (v.old i (by omega)) j ∧
    ∀ u, a.number v i j u = a.ticket v (v.old i (by omega)) j u :=
  ⟨dif_neg h,fun _ => dif_neg h⟩

theorem deep (i : Fin m) (j : Fin n) (h : ¬ r (v.p (v.g i)) ≤ t+1) :
    a.compressed v (v.g i) j = a.middle v i j ∧
    ∀ u, a.number v (v.g i) j u = a.ticket v i j u := by
  have w := a.large v _ j h
  rwa [v.recover] at w

theorem decode (i : Fin m) (j : Fin n) (u : ℕ) :
    a.number v (v.g i) j (a.localKey v i j u) = a.ticket v i j u := by
  unfold localKey
  split
  · exact (a.small v _ j ‹_›).2 _
  · exact (a.deep v _ j ‹_›).2 _

end Cover

end WilliamsSSE.Paper.ShortEdges
end
