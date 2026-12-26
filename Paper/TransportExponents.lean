import Paper.TransportPairs

/-! # Canonical exponents defined from truncated pivots alone -/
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

def pivotData (N : ℕ) (E : Mat m m) (i : Fin m) : Euler.P N where
  val := 1-Truncation.reduce (N+1) (resolved (N+1) (ints E) i i)
  clean := by
    let e : Fin m ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    have w : spare m e := fun i => i.isLt.ne
    have c := diag_result (Nat.succ_pos N) (legal_linear E) (List.nodup_finRange m)
      (fun i t => (t (List.mem_finRange _)).elim) e (w.off _)
    rw [Euler.ev,map_sub,map_one,resolved,pivot_aug _ c.1,sub_self]

def exponent (N : ℕ) (E : Mat m m) (i : Fin m) := Euler.coord 1 (pivotData N E i)

theorem Blueprint.euler (b : Blueprint (Nat.succ_pos N) E recipe) (i : Fin m) :
    exponent N E i=census N (recipe i) := by
  rw [exponent,← Euler.euler,← Euler.product,← census_representation (b i).within]
  apply Units.ext
  rw [Euler.units_val]
  change 1-(1-Truncation.reduce (N+1) (resolved (N+1) (ints E) i i))=_
  rw [sub_sub_cancel]
  exact (b i).product

theorem exponent_nonneg (E : Mat m m) (i : Fin m) (a : Fin N) :
    0 ≤ exponent N E i a := by
  obtain ⟨f,b⟩ := design (Nat.succ_pos N) E
  rw [b.euler i,census]
  exact Int.natCast_nonneg _

theorem pivot_product (E : Mat m m) (i : Fin m) (N : ℕ) :
    Truncation.reduce (N+1) (resolved (N+1) (ints E) i i)=
      ↑(∏ a : Fin N, zeta (Nat.succ_pos N) (a.val+1)^exponent N E i a) := by
  rw [← Euler.product,exponent,Euler.represent,Euler.units_val]
  change _ = 1-(1-Truncation.reduce (N+1) (resolved (N+1) (ints E) i i))
  rw [sub_sub_cancel]

end WilliamsSSE.Paper.Transport
end
