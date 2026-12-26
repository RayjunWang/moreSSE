import Paper.TransportCensus

/-! # Equality of the two endpoint matrices at high precision -/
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
variable {a' b' : (RingAt N)ˣ} {u v' : RingAt N}
open Sorting
variable {d₀ b₁ : ℕ} {g g' : List ℕ}
variable {xs ys : List (Fin n × ℕ)} {b₀' : Fin n}
variable {r : Lane n} {rs rt : List (Lane n)}
variable {r₀ : List ℕ} {G₀ : List (List ℕ)}
variable {recipe : Fin m → List ℕ}
variable {other : Fin d → List ℕ} {uK : 0 < K}

def capacity (f : Fin m → List ℕ) := (shapes f).flatten.length+m+m

theorem enough (l : capacity recipe ≤ n) : (ordered (shapes recipe)).length ≤ n := by
  rw [ordered,List.length_insertionSort]
  unfold capacity at l
  omega

theorem Blueprint.within (b : Blueprint h E recipe) : Within N (ordered (shapes recipe)) := by
  intro j t
  have p := (List.perm_insertionSort leLength (shapes recipe).flatten).mem_iff.mp t
  obtain ⟨l,x,w⟩ := List.mem_flatten.mp p
  rw [shapes,List.mem_reverse] at x
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp x
  exact ((b i).bounds _ w).2

theorem Blueprint.matching (a : Blueprint h E recipe) (b : Blueprint h J other)
    (x : Output h P (target n (ordered (shapes recipe))))
    (y : Output h Q (target n (ordered (shapes other))))
    (u : capacity recipe ≤ n) (v : capacity other ≤ n) (d : P.det=Q.det) :
    (reduce N).mapMatrix P=(reduce N).mapMatrix Q := by
  have f := x.determinant (enough u)
  rw [d,y.determinant (enough v)] at f
  have z := same_order h a.within b.within (Units.ext f.symm)
    (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
  rw [z] at x
  exact x.unique y

end WilliamsSSE.Paper.Transport
end
