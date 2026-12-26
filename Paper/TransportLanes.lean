import Paper.TransportOneBlock

/-! # Disjoint lists of vertices, one for each pivot -/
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
abbrev Lane (n : ℕ) := List (Fin n × ℕ) × Fin n
variable {r : Lane n} {rs rt : List (Lane n)}

def indices (r : Lane n) := deck r.1 r.2
def beginAt (r : Lane n) := firstAt r.1 r.2

def members (rs : List (Lane n)) := rs.flatMap indices
def assigned (rs : List (Lane n)) := rs.flatMap Prod.fst

def scheduled (h : 0 < N) (P : Matrix (Fin n) (Fin n) Z) (rs : List (Lane n)) :=
  ∀ r ∈ rs, Lengths h 1 (reduce N (P (beginAt r) (beginAt r))) (r.1.map Prod.snd) ∧
    ∀ j ∈ indices r, j ≠ beginAt r → EmptySlot P j

def starts (N k : ℕ) (e : Fin n ↪ ℕ) (P : Matrix (Fin n) (Fin n) Z) (rs : List (Lane n)) :=
  ((rs.map beginAt).map (pivot N k e P)).prod

theorem begin_mem (r : Lane n) : beginAt r ∈ indices r := first_mem _ _
theorem used_mem (t : r ∈ rs) (w : i ∈ indices r) : i ∈ members rs :=
  List.mem_flatMap.mpr ⟨_,t,w⟩

theorem member_in (t : r ∈ rs) : beginAt r ∈ members rs := used_mem t (begin_mem r)
theorem loop_in (t : (i,d) ∈ r.1) : i ∈ indices r :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_,t,rfl⟩)

theorem members_cons (r : Lane n) (rs : List (Lane n)) :
    members (r::rs) = indices r ++ members rs := by rw [members,List.flatMap_cons];rfl

theorem assigned_cons (r : Lane n) (rs : List (Lane n)) :
    assigned (r::rs) = r.1 ++ assigned rs := by rw [assigned,List.flatMap_cons];rfl

theorem starts_cons (r : Lane n) (rs : List (Lane n)) :
    starts N k e P (r::rs)=pivot N k e P (beginAt r)*starts N k e P rs := rfl

theorem scheduled.tail (g : scheduled h P (r::rs)) (d : (indices r).Disjoint (members rs))
    (y : Leaves P Q (indices r)) : scheduled h Q rs := by
  intro a t
  obtain ⟨u,v⟩ := g _ (List.mem_cons_of_mem _ t)
  rw [y.same _ (fun c => d c (member_in t))]
  exact ⟨u,fun i b l => y.unused i (fun c => d c (used_mem t b)) (v i b l)⟩

theorem starts_outside (d : s.Disjoint (members rs)) (y : Leaves P Q s) :
    starts N k e Q rs=starts N k e P rs := by
  rw [starts,starts,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r t
  simp only [Function.comp_apply,pivot,y.same _ (fun c => d c (member_in t))]

end WilliamsSSE.Paper.Transport
end
