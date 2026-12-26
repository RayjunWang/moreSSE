import Paper.TransportForkCost
import Paper.TransportSchedule

/-! # Allocating a terminal vertex for each family of loops -/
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

def deck (xs : List (Fin n × ℕ)) (b : Fin n) := xs.map Prod.fst ++ [b]

def firstAt : List (Fin n × ℕ) → Fin n → Fin n
  | [], b => b
  | x::_, _ => x.1

theorem first_mem (xs : List (Fin n × ℕ)) (b : Fin n) :
    firstAt xs b ∈ deck xs b := by
  cases xs <;> simp [firstAt,deck]

theorem last_mem (xs : List (Fin n × ℕ)) (b : Fin n) : b ∈ deck xs b := by simp [deck]

theorem deck_cons (x : Fin n × ℕ) :
    deck (x::xs) i=x.1::deck xs i := rfl

def slots (e : Fin n ↪ ℕ) (xs : List (Fin n × ℕ)) : List Sorting.Slot :=
  xs.map fun z => (e z.1,z.2)

def terms (h : 0 < N) (e : Fin n ↪ ℕ) (k : ℕ) (xs : List (Fin n × ℕ)) :=
  (torus h).word k (slots e xs)

theorem terms_nil (h : 0 < N) (e : Fin n ↪ ℕ) (k : ℕ) : terms h e k []=1 := rfl

theorem terms_cons : terms h e k ((p,d)::xs) = tor (e p) k (zeta h d) * terms h e k xs :=
  (torus h).cons k (e p,d) _

theorem terms_append : terms h e k (xs++ys)=terms h e k xs * terms h e k ys := by
  simp [terms,slots,Reading.word]

structure Quiet (h : 0 < N) (P : Matrix (Fin n) (Fin n) Z) : Prop where
  valid : Valid (castM P)
  all : ∀ i, Isolated (reduce N) P i

def spare (k : ℕ) (e : Fin n ↪ ℕ) := ∀ i, e i ≠ k

theorem spare.off (w : spare k e) (s : List (Fin n)) : k ∉ s.map e := by
  intro t
  obtain ⟨i,_,u⟩ := List.mem_map.mp t
  exact w i u

theorem mapped_not_mem (e : Fin n ↪ ℕ) (u : i ∉ s) : e i ∉ s.map e := by
  simpa [e.injective.eq_iff] using u

end WilliamsSSE.Paper.Transport
end
