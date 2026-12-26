import Paper.AddressEdge
import Paper.LocalGraph

/-! # The implicit graph recognizes exactly the localized isomorphisms -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Address
variable {q k m n N s : ℕ} {α : Type}
open Matrix Forms
variable {X Y : Tuple (Option (Fin s)) n} {A B : Forms.Square n}
open Search
variable {d δ : ℕ} {w : Option (Fin s) → ℤ} {P Q : Local.Mat n}

def graph (w : Option (Fin s) → ℤ) (d n N : ℕ) : Graph (vertices s n N) :=
  fun i j => edge w d N (tuple (s:=s) (n:=n) (N:=N) i) (tuple j) ||
    edge w d N (tuple j) (tuple i)

variable {i j : Node s n N} {K H : ℕ}

theorem graph_iff : edges (graph w d n N) i j ↔
    ∃ P Q, Local.Adj w d N (tuple i) (tuple j) P Q := by
  change graph w d n N i j = true ↔ _
  simp only [graph,Bool.or_eq_true]
  rw [edge_iff (vertex i) (vertex j),edge_iff (vertex j) (vertex i)]
  constructor
  · rintro (⟨P,Q,t⟩|⟨P,Q,t⟩)
    · exact ⟨P,Q,.inl t⟩
    exact ⟨Q,P,.inr t⟩
  rintro ⟨P,Q,p|p⟩
  · exact .inl ⟨_,_,p⟩
  exact .inr ⟨_,_,p⟩

theorem lift (h : Local.Travel w d N X Y P Q) :
    Relation.ReflTransGen (edges (graph w d n N)) (addr N X) (addr N Y) := by
  induction h with
  | edge p =>
    apply Relation.ReflTransGen.single
    rw [graph_iff,tuple_addr p.bounds.1,tuple_addr p.bounds.2]
    exact ⟨_,_,p⟩
  | join _ _ a b => exact a.trans b

theorem lower (h : Relation.ReflTransGen (edges (graph w d n N)) i j) :
    Local.Isomorphic w (tuple i) (tuple j) := by
  induction h with
  | refl => exact ⟨1,1,Local.read (d:=d) (N:=N) (.idle _)⟩
  | tail _ p ih =>
    obtain ⟨A,B,q⟩ := graph_iff.mp p
    obtain ⟨U,V,z⟩ := ih
    exact ⟨_,_,z.trans q.iso⟩

theorem characterize (l : N=Local.total n K d H) (a : Local.Captured w d K X)
    (x : Vertex H X) (y : Vertex H Y) :
    Relation.ReflTransGen (edges (graph w d n N)) (addr N X) (addr N Y) ↔
      Local.Isomorphic w X Y := by
  have t : H ≤ N := by rw [l];unfold Local.total Local.width Local.envelope;omega
  constructor
  · intro p
    have q := lower p
    rwa [tuple_addr (Local.vertex t x),tuple_addr (Local.vertex t y)] at q
  rintro ⟨P,Q,p⟩
  subst N
  exact lift ((Local.cleared a x y).mp p)

end WilliamsSSE.Paper.Address
