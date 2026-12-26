import Paper.CornerPower

/-! # Quantitative lifting data for the paths produced by the algorithm -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {a : Gauge (part e)} {r H N : ℕ}
variable {M R ℓ : ℕ}
open WilliamsSSE.Paper.Routes
variable {m j : ℕ}

def letters (s n M : ℕ) := 2*(Forms.tuples s n M).length+1
def time (s n M ℓ : ℕ) := s*((n+ℓ)*letters s n M)
def Cleared (Λ : Subring E) (z : E) (k : ℕ) (x y : E) := z^k*x ∈ Λ ∧ z^k*y ∈ Λ

theorem reading (u : BasisSize Λ o e b N) (v : BasisSize Λ o f c H)
    (p : z ∈ Λ) (a : ∀ y, Commute z y)
    (h : Forms.Fits M ℓ) (t : Forms.Fits d ℓ) (l : Forms.Vertex M (model o c))
    (w : Walk (Local.links (Local.coeff o z) d n M) m (model o c) (model o b) P Q)
    (q : m ≤ letters s n M) :
    ∃ r : Pair Λ z e f, r.matrix b c = P ∧ r.flip.matrix c b = Q ∧
      Cleared Λ z (time s n M ℓ) r.forward r.back := by
  obtain ⟨r,rfl,rfl⟩ := (exact_pair u.toData v.toData p a).mp (Local.read w.trail)
  obtain ⟨_,U,e,g,s⟩ := Local.walk h t l w
  exact ⟨r,rfl,rfl,two_sided u v p r (s.size.mono (Nat.mul_le_mul_left _ q)) e g⟩

theorem routed (u : BasisSize Λ o e b N) (v : BasisSize Λ o f c H)
    (p : z ∈ Λ) (a : ∀ y, Commute z y)
    (h : Forms.Fits M ℓ) (t : Forms.Fits d ℓ) (l : Forms.Vertex M (model o c))
    (q : route (Local.links (Local.coeff o z) d n M) (model o c) (model o b) = some (P,Q)) :
    ∃ r : Pair Λ z e f, r.matrix b c = P ∧ r.flip.matrix c b = Q ∧
      Cleared Λ z (time s n M ℓ) r.forward r.back := by
  obtain ⟨m,l',w⟩ := Routes.length q
  have m' := l'.trans (Local.depth_bound _ _ l)
  exact reading u v p a h t l w (by unfold letters;omega)

theorem loops (u : BasisSize Λ o e b N) (p : z ∈ Λ) (a : ∀ y, Commute z y)
    (h : Forms.Fits M ℓ) (t : Forms.Fits d ℓ) (l : Forms.Vertex M (model o b))
    (q : P ∈ generators (Local.links (Local.coeff o z) d n M) (model o b)) :
    ∃ r : Pair Λ z e e, r.matrix b b = P ∧ Cleared Λ z (time s n M ℓ) r.forward r.back := by
  obtain ⟨Q,m,f,w⟩ := Routes.closed (Local.reversible ..) q
  have j := Local.depth_bound (Local.coeff o z) d l
  obtain ⟨r,k,_,v⟩ := reading u u p a h t l w (by unfold letters;omega)
  exact ⟨r,k,v⟩

def timeBits (s n ℓ : ℕ) := s + (n+ℓ + (1+Forms.tupleBits s n ℓ+0+1))

theorem time_size (s n : ℕ) (h : Forms.Fits M ℓ) :
    Forms.Fits (time s n M ℓ) (timeBits s n ℓ) :=
  (Forms.count s).mul ((Forms.count (n+ℓ)).mul ((Forms.twoBit.mul
    (Forms.tuple_bound_bits s n h)).add Forms.oneBit))

end WilliamsSSE.Paper.Corner
end
