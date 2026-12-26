import Paper.TransportTake
import Paper.EulerUnits

/-! # Which lengths can be extracted from a diagonal series? -/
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

/-- A list of extractions, including the evidence for every edge choice. -/
inductive Lengths (h : 0 < N) : ℕ → RingAt N → List ℕ → Prop
  | nil (d : ℕ) : Lengths h d 1 []
  | cons {d i : ℕ} {a : RingAt N} {l : List ℕ} : d ≤ i → 0 < i → i < N →
      (∀ y : Z, reduce N y = (zeta h i:RingAt N)*a → 1 ≤ (1-y).coeff i) →
      Lengths h i a l → Lengths h d ((zeta h i:RingAt N)*a) (i::l)

theorem Lengths.bounds (b : Lengths h d₀ u g) :
    ∀ i ∈ g, d₀ ≤ i ∧ 0 < i ∧ i < N := by
  induction b with
  | nil => simp
  | @cons d i a l w z t _ _ ih =>
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨w,z,t⟩
    obtain ⟨k,f⟩ := ih _ m
    exact ⟨w.trans k,f⟩

theorem Lengths.sorted (b : Lengths h d₀ u g) :
    g.Pairwise (· ≤ ·) := by
  induction b with
  | nil => simp
  | cons _ _ _ _ v ih =>
    rw [List.pairwise_cons]
    exact ⟨fun j t => (v.bounds j t).1,ih⟩

theorem Lengths.product (b : Lengths h d₀ u g) :
    u=↑(g.map (zeta h)).prod := by
  induction b with
  | nil => simp
  | cons _ _ _ _ _ ih => rw [List.map_cons,List.prod_cons,Units.val_mul,ih]

theorem Lengths.weak (b : Lengths h d₀ u g) (t : d ≤ d₀) :
    Lengths h d u g := by
  cases b with
  | nil => exact .nil _
  | cons w z f a v => exact .cons (t.trans w) z f a v

theorem reduce_coeff (u : reduce N x=reduce N y) (w : d < N) : x.coeff d=y.coeff d := by
  rw [← sub_eq_zero,← map_sub,Euler.zero_mod,Polynomial.X_pow_dvd_iff] at u
  have a := u d w
  rwa [Polynomial.coeff_sub,sub_eq_zero] at a

end WilliamsSSE.Paper.Transport
end
