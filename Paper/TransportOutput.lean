import Paper.TransportBlueprint
import Paper.TransportAllBlocks

/-! # Positive normalization with all vertices preassigned -/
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

structure Output (h : 0 < N) (P : Matrix (Fin n) (Fin n) Z)
    (xs : List (Fin n × ℕ)) : Prop extends Quiet h P where
  known : Given h P xs
  unused : ∀ i ∉ xs.map Prod.fst, reduce N (P i i)=1

theorem Origin.subset (o : Origin X recipe rs) : active X ⊆ members rs := by
  intro i t
  obtain ⟨r,u,rfl⟩ := (o.active_mem i).mp t
  exact member_in u

theorem Origin.other (o : Origin X recipe rs) (y : Leaves (placed N X B) Q (members rs))
    (b : ∀ r ∈ rs, reduce N (Q r.2 r.2)=1) :
    ∀ i ∉ (assigned rs).map Prod.fst, reduce N (Q i i)=1 := by
  intro i t
  by_cases u : i ∈ members rs
  · have w := (all_members rs).mem_iff.mp u
    rw [List.mem_append,or_iff_right t,terminals,List.mem_map] at w
    obtain ⟨r,x,rfl⟩ := w
    exact b r x
  have g : i ∉ active X := fun j => u (o.subset j)
  rw [y.same i u,(placed_empty N B g).2,map_one]

theorem Blueprint.normalize (b : Blueprint h E recipe) (o : Origin X recipe rs)
    (nd : (members rs).Nodup) (v : Model (Bridge.turn (ints E)) a₀) (w : spare k e) :
    ∃ Q, Output h Q (assigned rs) ∧
      Pass e (members rs) (present X (ints E)) Q (norm N k e X (ints E))
        (terms h e k (assigned rs)) := by
  obtain ⟨d,f⟩ := placed_result h v w X
  obtain ⟨Q,t,y,g,i,j⟩ := extract_all d w nd (b.scheduled o nd)
  have z : pivots N k e (placed N X (ints E)) (active X)=
      starts N k e (placed N X (ints E)) rs := by rw [pivots,active,o.heads,starts]
  rw [z] at f
  exact ⟨Q,⟨t,g,o.other y i⟩,(f.mono o.subset).join j⟩

end WilliamsSSE.Paper.Transport
end
