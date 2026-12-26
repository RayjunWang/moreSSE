import Paper.ShortAllowed
import Paper.ShortInjective

/-!
# Every allowed name has a local lift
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

theorem interior_key (x : Vertex H P) (v : Interior H P) (b : ℕ) : key x (.inr v) b = b := by
  cases x <;> rfl

theorem realized (z : Site H (Fin n)) (y : Vertex H P) (b : ℕ)
    (k : Allowed z y b) :
    ∃ x u, site x = z ∧ u < weight x y ∧ key x y u = b := by
  rcases y with j|v
  · exact last_lift _ _ _ k.1 k.2
  · refine ⟨prev v,0,k.1.symm,(into _ _ _).mpr ⟨rfl,rfl⟩,?_⟩
    exact (interior_key _ _ _).trans k.2.symm

theorem sound (x y : Vertex H P) (b : ℕ) (h : b < weight x y) :
    Allowed (site x) y (key x y b) := by
  rcases y with j|v
  · have e := visible x j b h
    simp [Allowed,site,height,e]
  obtain ⟨rfl,rfl⟩ := (into _ _ _).mp h
  exact ⟨rfl,interior_key _ _ _⟩

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
