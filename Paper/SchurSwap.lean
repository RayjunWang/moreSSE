import Paper.SchurOrder

/-! # The adjacent change, with every remaining slot still present -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}

def price (h : 0 < N) (a : SG.Vector N) := (encode h (-a)).val

theorem price_zero (h : 0 < N) : price h 0=1 := by
  rw [price,neg_zero,encode_zero];rfl

theorem price_add (h : 0 < N) (a b : SG.Vector N) :
    price h (a+b)=price h a * price h b := by
  rw [price,neg_add,encode_add];rfl

theorem price_comm (h : 0 < N) (a : SG.Vector N) (z : St (RingAt N)) :
    Commute (price h a) z := kernel_central (encode h (-a)).property.1 z

def payment (h : 0 < N) (M : Table (RingAt N)) (p q : ℕ) :=
  crossing h (M p p) (M p q) (M q p) (M q q)

theorem Legal.inside (g : Legal h M p q) (pq : p ≠ q) (pk : p ≠ k) (qk : q ≠ k) :
    inner M q p k=price h (payment h M p q)*inner M p q k := by
  obtain ⟨a,d,u,ha,hd,e,t⟩ :=
    TriangleSymbol.interchange pq pk qk g.first g.cross g.second
  have w : delta M p q=↑(a*u*d) := e
  have x : delta M p q=↑(a*(u*d)) := by rw [← mul_assoc,w]
  have y : delta M q p=↑(d*(a*u)) := by rw [mul_comm d,delta_symm _ q,w]
  rw [g.inner_eq a _ ha.symm x,g.symm.inner_eq d _ hd.symm y]
  exact t

theorem adjacent (g : Legal h M p q) (pq : p ≠ q) (pk : p ≠ k) (qk : q ≠ k)
    (kn : k ∉ l) (pn : p ∉ l) (qn : q ∉ l) (nd : l.Nodup) :
    lift k (q::p::l) M=price h (payment h M p q)*lift k (p::q::l) M := by
  rw [collect pq.symm qk pk kn qn pn nd,collect pq pk qk kn pn qn nd,
    g.inside pq pk qk,← g.left_eq pn qn,← g.right_eq pn qn,← g.order,
    mul_assoc (price _ _) (inner _ _ _ _),← (price_comm _ _ _).left_comm,
    ← (price_comm _ _ _).left_comm]

end WilliamsSSE.Paper.SchurLift
end
