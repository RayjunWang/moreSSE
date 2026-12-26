import Paper.TransportPass

/-! # The Schur word for a submatrix, on its own slots -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transport
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Williams.Congruence Williams.Congruence.Slots WilliamsSSE.Bridge
open Williams.StationaryTriangles Layers SchurLift
variable {n N k K : ℕ} {e : Fin n ↪ ℕ} {h : 0 < N}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q D : Matrix (Fin n) (Fin n) Z} {a b c : Fin n → M}
  {U V W : St (RingAt N)} {v w : SG.Vector N}
open Matrix Finset
variable {m d l : ℕ} {X : Fin m ↪ Fin n} {Y : Fin d ↪ Fin n}
  {T : Fin l ↪ Fin n} {R : Type} [CommRing R]
variable {A : Matrix (Fin m) (Fin d) ℤ} {C : Matrix (Fin d) (Fin m) ℤ}
  {a₀ : Fin m → M} {b₀ : Fin d → M}
variable {B : Matrix (Fin m) (Fin m) ℤ} {F : Matrix (Fin d) (Fin d) ℤ}
  {G : Matrix (Fin l) (Fin l) ℤ} {c₀ : Fin l → M} {z z' : SG.Vector N}

open Signed Williams.Components Williams.PositiveDelay Williams.Rounding Williams.Crossing
open Williams.Subdivision Williams.Action Williams.Rounding.Hub
open Filter WilliamsSSE.Delay
variable {E : Mat m m} {J : Mat d d}
variable {i j p q : Fin n} {L : Matrix (Fin n) (Fin n) Z} {x y : Z}
open Scan
variable {s t : List (Fin n)} {f : Vec (RingAt N)}
  {Y₁ Y₂ : Table (RingAt N)}
open TriangleSymbol
variable {l₁ l₂ r₁ r₂ : St (RingAt N)} {α β γ : ℕ}

def readAt (N : ℕ) (e : Fin n ↪ ℕ) (P : Matrix (Fin n) (Fin n) Z) :=
  put e ((reduce N).mapMatrix P)

theorem readAt_entry (e : Fin n ↪ ℕ) (N : ℕ) (P : Matrix (Fin n) (Fin n) Z)
    (i j : Fin n) : readAt N e P (e i) (e j)=reduce N (P i j) :=
  put_named _ _ i j

def normal (N k : ℕ) (e : Fin n ↪ ℕ) (s : List (Fin n)) (P : Matrix (Fin n) (Fin n) Z) :=
  lift k (s.map e) (readAt N e P)

def pivot (N k : ℕ) (e : Fin n ↪ ℕ) (P : Matrix (Fin n) (Fin n) Z) (p : Fin n) :=
  H (e p) k (reduce N (P p p)) (recip (reduce N (P p p)))

theorem normal_step (c : Valid (castM P)) (h : 0 < N) (e : Fin n ↪ ℕ) (k : ℕ)
    (pn : p ∉ s) (nd : s.Nodup) :
    Valid (castM (separate N P p s)) ∧
    Pass e (p::s) P (separate N P p s) (normal N k e (p::s) P)
      (normal N k e s (separate N P p s)*pivot N k e P p) := by
  have a (i : Fin n) (_ : i ∈ s) :
      left (readAt N e P) (e p) (e i)=reduce N (P i p)*recip (reduce N (P p p)) := by
    rw [SchurLift.left,readAt_entry,readAt_entry]
  have b (i : Fin n) (_ : i ∈ s) :
      right (readAt N e P) (e p) (e i)=reduce N (P p i)*recip (reduce N (P p p)) := by
    rw [SchurLift.right,readAt_entry,readAt_entry]
  obtain ⟨t,g⟩ := separation c pn nd a b
  refine ⟨t,_,_,g,(Inside.column e pn _).inv,Inside.row e pn _,?_⟩
  have r : Agree (eliminate (readAt N e P) (e p))
      (readAt N e (separate N P p s)) (s.map e) := by
    intro i hi j hj
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp hi
    obtain ⟨j,v,rfl⟩ := List.mem_map.mp hj
    rw [SchurLift.eliminate,a i u,readAt_entry,readAt_entry,readAt_entry,separate_inner h c pn u v]
  rw [normal,normal,List.map_cons,SchurLift.lift,inv_mul_cancel_left,congruent r,diagWord,
    readAt_entry,pivot,mul_assoc]

end WilliamsSSE.Paper.Transport
end
