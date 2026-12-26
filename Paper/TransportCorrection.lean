import Paper.TransportLower

/-! # Computing the endpoint correction from the lengths, with the names erased -/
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

def unlabelled (l : List ℕ) : List Sorting.Slot := l.map fun i => (0,i)

def correction (h : 0 < N) (G₀ : List (List ℕ)) :=
  Sorting.cost (torus h).pair (unlabelled G₀.flatten)

theorem cost_erase (xs : List Sorting.Slot) (c : ℕ → ℕ → SG.Vector N) :
    Sorting.cost c xs=Sorting.cost c (unlabelled (xs.map Prod.snd)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.map_cons,unlabelled,List.map_cons,Sorting.cost,Sorting.cost,ih]
    congr 1
    simp [Sorting.row,List.map_map,charge,byLength,Function.comp_def]
    rfl

theorem cost_assigned (a : Allocated e G₀ rs) (h : 0 < N) :
    Sorting.cost (torus h).pair (slots e (assigned rs))=correction h G₀ := by
  rw [cost_erase]
  have y : (slots e (assigned rs)).map Prod.snd=G₀.flatten := by
    rw [slots,List.map_map]
    exact (listed rs).trans (congrArg List.flatten a.pattern)
  rw [y]
  rfl

theorem slots_nd (a : Allocated e G₀ rs) :
    ((slots e (assigned rs)).map Prod.fst).Nodup := by
  have t := (List.nodup_append'.mp ((all_members rs).nodup_iff.mp a.nd)).1
  rw [slots,List.map_map]
  simpa only [List.map_map,Function.comp_def] using t.map e.injective

theorem slots_spare (e : Fin n ↪ ℕ) (w : spare k e) (xs : List (Fin n × ℕ)) :
    k ∉ (slots e xs).map Prod.fst := by
  rw [slots,List.map_map]
  simpa only [List.map_map,Function.comp_def] using w.off (xs.map Prod.fst)

theorem sorted_cost (a : Allocated e G₀ rs) (w : spare k e) (h : 0 < N) :
    terms h e k (assigned rs)=(encode h (correction h G₀)).val *
      terms h e k (target n (ordered G₀)) := by
  have y := (torus h).sorting k _ (slots_spare e w _) (slots_nd a)
  rw [a.final,cost_assigned a h] at y
  exact y

end WilliamsSSE.Paper.Transport
end
