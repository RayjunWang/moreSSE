import Paper.ShortVertices

/-!
# Predecessors, final steps, and edge numbers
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

def prev (v : Interior H P) : Vertex H P :=
  if h : v.2.val = 0 then .inl v.1.1.1.1 else
    .inr ⟨v.1,⟨v.2.val-1,by omega⟩⟩

theorem previous (v : Interior H P) :
    pos (prev v) = v.2.val ∧ source (prev v) = v.1.1.1.1 := by
  unfold prev
  split <;> simp [source,pos] <;> omega

def last : Vertex H P → Fin n → ℕ
  | .inl i, j => count P 0 i j
  | .inr v, j => if v.2.val+1 = v.1.1.2.val ∧ v.1.1.1.2 = j then 1 else 0

def weight (x : Vertex H P) : Vertex H P → ℕ
  | .inl j => last x j
  | .inr v => if x = prev v then 1 else 0

def key : Vertex H P → Vertex H P → ℕ → ℕ
  | .inr v, .inl _, _ => v.1.2.val
  | _, _, u => u

def graph (e : Fin m ≃ Vertex H P) : Mat m m :=
  Matrix.of fun i j => weight (e i) (e j)

def clock (u : Fin n → M) (x : Vertex H P) : M := (X:Z)^pos x • u (source x)

theorem label (u : Fin n → M) (x : Vertex H P) :
    Delay.labels H u (site x) = clock u x := by
  simp [Delay.labels,clock,site]

theorem into (x : Vertex H P) (v : Interior H P) (b : ℕ) :
    b < weight x (.inr v) ↔ x = prev v ∧ b = 0 := by
  simp only [weight]
  split <;> simp_all

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
