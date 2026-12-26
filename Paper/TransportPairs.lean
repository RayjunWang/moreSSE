import Paper.TransportBlocks

/-! # The vertex sum runs over descending pairs, with no diagonal contribution -/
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

def crossingSum (h : 0 < N) (u : Fin m → ℕ → ℕ) :=
  ∑ i : Fin m, ∑ j : Fin m, if j < i then pairSum h (u i) (u j) else 0

def frequencies (f : Fin m → List ℕ) (i : Fin m) (j : ℕ) := (f i).count j

theorem crossing_step (h : 0 < N) (u : Fin (m+1) → ℕ → ℕ) :
    crossingSum h u = crossingSum h (u ∘ Fin.castSucc) +
      ∑ i : Fin m, pairSum h (u (Fin.last m)) (u i.castSucc) := by
  rw [crossingSum,Fin.sum_univ_castSucc,crossingSum]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [Fin.sum_univ_castSucc]
    simp [not_lt.mpr (Fin.le_last i.castSucc)]
  rw [Fin.sum_univ_castSucc]
  simp

theorem crossing_lists (h : 0 < N) (f : Fin m → List ℕ) :
    vertexCost (Icc 1 N) (torus h).pair ((shapes f).map unlabelled)=
      crossingSum h (frequencies f) := by
  induction m with
  | zero => simp [shapes,vertexCost,crossingSum]
  | succ m ih =>
    have q : frequencies f ∘ Fin.castSucc=frequencies (f ∘ Fin.castSucc) := rfl
    rw [crossing_step,q,add_comm (crossingSum _ _),← ih]
    rw [shapes,List.ofFn_succ_last,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.map_cons,vertexCost]
    congr 1
    rw [List.map_reverse,List.map_reverse,List.sum_reverse,
      List.map_ofFn,List.map_ofFn,List.sum_ofFn]
    apply sum_congr rfl
    intro i _
    exact pair_sum h _ _

end WilliamsSSE.Paper.Transport
end
