import Paper.TransportDeck

/-! # Information needed to pass to the next family -/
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

structure Leaves (P Q : Matrix (Fin n) (Fin n) Z) (s : List (Fin n)) : Prop where
  same : ∀ i ∉ s, Q i i=P i i
  unused : ∀ i ∉ s, EmptySlot P i → EmptySlot Q i

def Given (h : 0 < N) (P : Matrix (Fin n) (Fin n) Z) (xs : List (Fin n × ℕ)) :=
  ∀ a ∈ xs, reduce N (P a.1 a.1)=(zeta h a.2:RingAt N)

theorem Leaves.refl (P : Matrix (Fin n) (Fin n) Z) (s : List (Fin n)) : Leaves P P s :=
  ⟨fun _ _ => rfl,fun _ _ u => u⟩

theorem Leaves.mono (a : Leaves P Q s) (u : s ⊆ t) : Leaves P Q t :=
  ⟨fun i w => a.same i (fun g => w (u g)),fun i w => a.unused i (fun g => w (u g))⟩

theorem Leaves.join (a : Leaves P Q s) (b : Leaves Q D s) : Leaves P D s :=
  ⟨fun i t => (b.same i t).trans (a.same i t),fun i t v => b.unused i t (a.unused i t v)⟩

theorem Leaves.given (a : Leaves P Q s) (b : Given h P xs)
    (t : ∀ z ∈ xs, z.1 ∉ s) : Given h Q xs := by
  intro z u
  rw [a.same z.1 (t z u)]
  exact b z u

theorem Leaves.detach (ne : p ≠ q) :
    Leaves P (Transport.detach N P p q x) [p,q] := by
  constructor
  · intro i t
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at t
    exact detach_off t.1 t.2
  intro i t a
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at t
  exact detach_empty a ne t.1 t.2

theorem Given.append (a : Given h P xs) (b : Given h P ys) : Given h P (xs++ys) := by
  intro z u
  exact (List.mem_append.mp u).elim (a z) (b z)

end WilliamsSSE.Paper.Transport
end
