import Paper.ShortPrivateEntry

/-!
# Projecting each private site to its source and elapsed time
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

def locate (e : Fin m ≃ Vertex H P) (o : Fin l ≃ Site H (Fin n)) (i : Fin m) :=
  o.symm (site (e i))

def digit (e : Fin m ≃ Vertex H P) (i j : Fin m) (u : ℕ) := key (e i) (e j) u

theorem numbers (e : Fin m ≃ Vertex H P) (w : Companion o P D) :
    Rows (locate e o) Always (graph e) ((cut D (up o) 0).submatrix id (locate e o))
      (digit e) where
  land i j u _ f := by
    apply (exact_cut w (locate e o i) (e j) _).mpr
    rw [locate,Equiv.apply_symm_apply]
    exact sound (e i) (e j) u f
  once i k j u b _ _ s t f h := by
    have z := distinct (e i) (e k) (e j) u b s t (o.symm.injective f) h
    exact ⟨e.injective z.1,z.2⟩
  reach x j u f := by
    obtain ⟨y,b,p,k,q⟩ := realized (o x) (e j) u ((exact_cut w _ _ _).mp f)
    refine ⟨e.symm y,b,trivial,?_,?_,?_⟩
    · simp [locate,p]
    · simpa [graph] using k
    · simpa [digit] using q

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
