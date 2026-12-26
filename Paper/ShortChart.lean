import Paper.ShortOriginal

/-!
# The canonical private subdivision covers the delay graph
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

theorem weight_at_base (e : Fin m ≃ Vertex H P) (w : Companion o P D)
    (i j : Fin m) (s : depth o (locate e o i) ≤ 0) :
    graph e i j = cut D (up o) 0 (locate e o i) (locate e o j) := by
  have row := numbers e w
  have f (b : ℕ) :
      b < graph e i j ↔ b < cut D (up o) 0 (locate e o i) (locate e o j) := by
    constructor
    · intro p
      have q := row.land i j b trivial p
      rw [unchanged e o i j b s] at q
      exact q
    intro q
    obtain ⟨k,u,_,p,h,y⟩ := row.reach (locate e o i) j b q
    obtain rfl := (first e o _ s).unique p rfl
    rwa [← y,unchanged _ _ _ _ _ s]
  exact le_antisymm (le_of_not_gt (fun h => (lt_irrefl _ ((f _).mp h))))
    (le_of_not_gt (fun h => (lt_irrefl _ ((f _).mpr h))))

def cover (e : Fin m ≃ Vertex H P) (w : Companion o P D) :
    Cover (graph e) (cut D (up o) 0) (depth o) 0 where
  loc := locate e o
  key := digit e
  numbered := numbers e w
  first := first e o
  eq := weight_at_base e w
  unchanged := unchanged e o

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
