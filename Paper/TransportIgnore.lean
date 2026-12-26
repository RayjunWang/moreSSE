import Paper.TransportCutoff

/-! # Lengths above the cutoff have zero inversion charge -/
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

theorem long_row (h : 0 < N) {a : ℕ} (v : N ≤ a) (g : List ℕ) :
    Sorting.row (torus h).pair (0,a) (unlabelled g)=0 := by
  induction g with
  | nil => simp [unlabelled,Sorting.row]
  | cons b g ih =>
    change Sorting.row _ _ ((0,b)::unlabelled g) = _
    rw [row_cons,ih,add_zero,charge]
    split
    · rfl
    exact high_pair h (.inl v)

theorem short_row (h : 0 < N) (a : ℕ) (g : List ℕ) :
    Sorting.row (torus h).pair (0,a) (unlabelled (short (N+1) g)) =
      Sorting.row (torus h).pair (0,a) (unlabelled g) := by
  induction g with
  | nil => rfl
  | cons b g ih =>
    rw [short_cons]
    change _ = Sorting.row _ _ ((0,b)::unlabelled g)
    rw [row_cons]
    split
    · change Sorting.row _ _ ((0,b)::unlabelled (short (N+1) g))=_
      rw [row_cons,ih]
    next v =>
      rw [ih,charge]
      have q := high_pair h (a:=a) (b:=b) (.inr (by omega))
      simp [q]

theorem short_cost (h : 0 < N) (g : List ℕ) :
    Sorting.cost (torus h).pair (unlabelled (short (N+1) g)) =
      Sorting.cost (torus h).pair (unlabelled g) := by
  induction g with
  | nil => rfl
  | cons b g ih =>
    rw [short_cons]
    change _ = Sorting.cost _ ((0,b)::unlabelled g)
    rw [Sorting.cost]
    split
    · change Sorting.cost _ ((0,b)::unlabelled (short (N+1) g))=_
      rw [Sorting.cost,short_row,ih]
    next v => rw [ih,long_row h (by omega : N ≤ b),zero_add]

theorem Blueprint.cost_eq (a : Blueprint uK E recipe) {f : Fin m → List ℕ}
    (b : Blueprint (Nat.succ_pos N) E f) (t : N+1 ≤ K) (h : 0 < N) :
    correction h (shapes recipe)=correction h (shapes f) := by
  have l : short (N+1) (shapes recipe).flatten=(shapes f).flatten := by
    rw [short,List.filter_flatten,shapes,List.map_reverse,List.map_ofFn]
    exact congrArg (fun d => (List.ofFn d).reverse.flatten) (funext (a.truncate b t))
  rw [correction,correction,← short_cost, l]

end WilliamsSSE.Paper.Transport
end
