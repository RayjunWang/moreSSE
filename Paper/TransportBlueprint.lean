import Paper.TransportPlace
import Paper.TransportOrigin

/-! # The list of low loop lengths computed at each original pivot -/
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

def Blueprint (h : 0 < N) (E : Mat m m) (recipe : Fin m → List ℕ) :=
  ∀ i, Lengths h 1 (reduce N (resolved N (ints E) i i)) (recipe i)

theorem placed_result (h : 0 < N) (d : Model (Bridge.turn (ints E)) a₀)
    (w : spare k e) (X : Fin m ↪ Fin n) :
    Quiet h (placed N X (ints E)) ∧
    Pass e (active X) (present X (ints E)) (placed N X (ints E)) (norm N k e X (ints E))
      (pivots N k e (placed N X (ints E)) (active X)) := by
  have nd : (active X).Nodup := List.nodup_ofFn.mpr X.injective
  obtain ⟨r,g,a⟩ := diag_result h (pad X d).valid nd
    (fun _ b => (missing_slot b).isolated _) e (w.off _)
  rw [active_norm] at a
  exact ⟨⟨r,g⟩,a⟩

theorem design (h : 0 < N) (E : Mat m m) :
    ∃ recipe, Blueprint h E recipe := by
  let e : Fin m ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have k : spare m e := fun i => i.isLt.ne
  have v := diag_result h (legal_linear E) (List.nodup_finRange m)
    (fun i t => (t (List.mem_finRange _)).elim) e (k.off _)
  choose f g using lengths h v.1
  exact ⟨f,g⟩

theorem Origin.active_mem (o : Origin X recipe rs) (i : Fin n) :
    i ∈ active X ↔ ∃ r ∈ rs, beginAt r=i := by
  rw [active,← List.mem_reverse,o.heads,List.mem_map]

theorem Blueprint.scheduled (b : Blueprint h E recipe) (o : Origin X recipe rs)
    (nd : (members rs).Nodup) : Transport.scheduled h (placed N X (ints E)) rs := by
  intro r u
  obtain ⟨i,w,t⟩ := o.correspond _ u
  constructor
  · rw [w,t,placed_entry]
    exact b i
  intro j hn hn'
  apply placed_empty
  rw [o.active_mem]
  rintro ⟨a,f,rfl⟩
  exact hn' (congrArg beginAt (unique_begin nd r a u f hn).symm)

end WilliamsSSE.Paper.Transport
end
