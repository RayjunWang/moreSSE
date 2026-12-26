import Paper.TransportIgnore

/-! # The endpoint correction from multiplicities at the small precision -/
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

theorem Blueprint.prepared (b : Blueprint (Nat.succ_pos N) E recipe) :
    ∀ t ∈ (shapes recipe).map unlabelled,
      rangeOK (Icc 1 N) t ∧ t.Pairwise byLength := by
  intro t w
  obtain ⟨g,d,rfl⟩ := List.mem_map.mp w
  rw [shapes,List.mem_reverse] at d
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp d
  constructor
  · intro x v
    obtain ⟨k,z,rfl⟩ := List.mem_map.mp v
    obtain ⟨_,a,c⟩ := (b i).bounds k z
    exact mem_Icc.mpr ⟨a,Nat.le_of_lt_succ c⟩
  exact List.pairwise_map.mpr (b i).sorted

theorem Blueprint.blocks (b : Blueprint (Nat.succ_pos N) E recipe) (h : 0 < N) :
    correction h (shapes recipe) =
      vertexCost (Icc 1 N) (torus h).pair ((shapes recipe).map unlabelled) := by
  rw [← Sorting.blocks (torus h).pair b.prepared,correction,unlabelled,List.map_flatten]
  rfl

def pairSum (h : 0 < N) (u v : ℕ → ℕ) :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
    if b<a then (u a*v b) • (torus h).pair a b else 0

theorem count_erase (g : List ℕ) (i : ℕ) :
    Sorting.count (unlabelled g) i=g.count i := by
  simp [Sorting.count,unlabelled,Function.comp_def]

theorem pair_sum (h : 0 < N) (g l : List ℕ) :
    blockCost (Icc 1 N) (torus h).pair (unlabelled g) (unlabelled l)=
      pairSum h (fun i => g.count i) (fun i => l.count i) := by
  simp only [blockCost,pairSum,count_erase]

end WilliamsSSE.Paper.Transport
end
