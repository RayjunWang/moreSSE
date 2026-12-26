import Paper.ShortModel

/-!
# Named weighted edges and the vertices of their private chains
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

/-- The index p counts the private vertices, so the length is p+1. -/
def count (P : Matrix (Fin n) (Fin n) Z) (p : ℕ) (i j : Fin n) : ℕ :=
  (-(Elementary.layer P (p+1) i j)).toNat

abbrev Edge (H : ℕ) (P : Matrix (Fin n) (Fin n) Z) :=
  Σ x : (Fin n × Fin n) × Fin (H+1), Fin (count P x.2 x.1.1 x.1.2)

abbrev Interior (H : ℕ) (P : Matrix (Fin n) (Fin n) Z) :=
  Σ e : Edge H P, Fin e.1.2.val

abbrev Vertex (H : ℕ) (P : Matrix (Fin n) (Fin n) Z) := Fin n ⊕ Interior H P

def source : Vertex H P → Fin n
  | .inl i => i
  | .inr v => v.1.1.1.1

def pos : Vertex H P → ℕ
  | .inl _ => 0
  | .inr v => v.2.val + 1

theorem bounded (x : Vertex H P) : pos x ≤ H := by
  rcases x with i|v
  · exact Nat.zero_le _
  · exact le_trans v.2.isLt (Nat.le_of_lt_succ v.1.1.2.isLt)

def site (x : Vertex H P) : Site H (Fin n) :=
  (⟨-(pos x : ℤ),by
    have := bounded x
    exact ⟨by omega,by omega⟩⟩,source x)

theorem same_site (x y : Vertex H P) :
    site x = site y ↔ pos x = pos y ∧ source x = source y := by
  simp [site,Prod.ext_iff,Subtype.ext_iff]

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
