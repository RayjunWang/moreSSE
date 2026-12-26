import Paper.TransportRestrict

/-! # Restricting the ordinary lift to the active positions -/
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
variable {r : ℕ}
variable {r₀ : List ℕ} {G₀ : List (List ℕ)}

def active (X : Fin m ↪ Fin n) := List.ofFn X

theorem missing_slot (v : i ∉ active X) : EmptySlot (present X B) i := by
  have off (j : Fin m) : X j ≠ i := fun t => v (List.mem_ofFn.mpr ⟨_,t⟩)
  have l (j : Fin n) : present X B i j=(1 : Matrix (Fin n) (Fin n) Z) i j ∧ present X B j i=(1 : Matrix (Fin n) (Fin n) Z) j i := by
    simp [present,spread,inclusion,Matrix.mul_apply,off]
  refine ⟨?_,by rw [(l i).1];simp⟩
  intro j t
  simp [(l j).1,(l j).2,t,t.symm]

theorem active_norm (e : Fin n ↪ ℕ) (N k : ℕ) (X : Fin m ↪ Fin n)
    (B : Matrix (Fin m) (Fin m) ℤ) :
    normal N k e (active X) (present X B)=norm N k e X B := by
  rw [normal,active,List.map_ofFn]
  apply SchurLift.congruent
  apply on_slots
  intro i j
  change readAt N e (present X B) (e (X i)) (e (X j)) =
    (reduce N).mapMatrix (Bridge.turn B) i j
  rw [readAt_entry,← active_restrict X B]
  rfl

def resolved (N : ℕ) (B : Matrix (Fin m) (Fin m) ℤ) :=
  Transport.diag N (List.finRange m) (Bridge.turn B)

def placed (N : ℕ) (X : Fin m ↪ Fin n) (B : Matrix (Fin m) (Fin m) ℤ) :=
  Transport.diag N (active X) (present X B)

theorem placed_entry (N : ℕ) (X : Fin m ↪ Fin n) (B : Matrix (Fin m) (Fin m) ℤ)
    (i j : Fin m) : placed N X B (X i) (X j)=resolved N B i j := by
  have t := diag_restrict X (List.finRange m) N (present X B)
  rw [← List.ofFn_eq_map,active_restrict] at t
  exact congrFun (congrFun t i) j

theorem placed_empty (N : ℕ) (B : Matrix (Fin m) (Fin m) ℤ) (w : i ∉ active X) :
    EmptySlot (placed N X B) i := diag_empty (missing_slot w) w

end WilliamsSSE.Paper.Transport
end
