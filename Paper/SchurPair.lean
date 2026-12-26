import Paper.SchurOrdered

/-! # Collecting two adjacent pivots without exchanging their torus factors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}

def inner (M : Table (RingAt N)) (p q k : ℕ) :=
  root q p (left M p q) *
    (diagWord (eliminate M p) q k * diagWord M p k * root p q (right M p q))

def L (M : Table (RingAt N)) (p q : ℕ) := left (eliminate M p) q
def W (M : Table (RingAt N)) (p q : ℕ) := right (eliminate M p) q

def LL (M : Table (RingAt N)) (p q : ℕ) :=
  combine (left M p) (L M p q) (left M p q)
def WW (M : Table (RingAt N)) (p q : ℕ) :=
  combine (right M p) (W M p q) (right M p q)

def outerL (M : Table (RingAt N)) (p q : ℕ) (l : List ℕ) :=
  (family _).col p (LL M p q) l * (family _).col q (L M p q) l
def outerW (M : Table (RingAt N)) (p q : ℕ) (l : List ℕ) :=
  (family _).row q (W M p q) l * (family _).row p (WW M p q) l

theorem collect (pq : p ≠ q) (pk : p ≠ k) (qk : q ≠ k)
    (kn : k ∉ l) (pn : p ∉ l) (qn : q ∉ l) (nd : l.Nodup) :
    lift k (p::q::l) M = outerL M p q l * (lift k l (eliminate (eliminate M p) q) *
        (inner M p q k * outerW M p q l)) := by
  rw [lift,lift]
  simp only [mul_assoc]
  rw [← mul_assoc,cols _ pn qn pq.symm]
  have t := outside pq pk qk pn kn qn (M p p) (recip (M p p)) (W M p q)
  have u := absent (M:=eliminate (eliminate M p) q) pq.symm qk pk kn qn pn nd (left M p q)
  change Commute (diagWord M p k) ((family _).row q (right (eliminate M p) q) l) at t
  rw [← t.left_comm, rows pn qn pq.symm]
  change outerL M p q l * root q p (left M p q) * _ = _
  rw [mul_assoc,u.left_comm]
  simp only [inner,outerW,W,WW,mul_assoc]

end WilliamsSSE.Paper.SchurLift
end
