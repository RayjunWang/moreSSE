import Paper.TransportDeck

/-! # The pivot calculation restricts to any embedded list of vertices -/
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

theorem param_restrict (X : Fin m ↪ Fin n) (I J : Fin m) (N : ℕ)
    (P : Matrix (Fin n) (Fin n) Z) :
    param N (P.submatrix X X) I J=param N P (X I) (X J) := by
  simp [param,Matrix.one_apply,X.injective.eq_iff]

theorem clear_restrict (X : Fin m ↪ Fin n) (p : Fin m) (l : List (Fin m))
    (N : ℕ) (P : Matrix (Fin n) (Fin n) Z) :
    (clear N P (X p) (l.map X)).submatrix X X=clear N (P.submatrix X X) p l := by
  ext i j : 1
  simp [clear,param_restrict,X.injective.eq_iff]

theorem separate_restrict (X : Fin m ↪ Fin n) (p : Fin m) (l : List (Fin m))
    (N : ℕ) (P : Matrix (Fin n) (Fin n) Z) :
    (separate N P (X p) (l.map X)).submatrix X X=separate N (P.submatrix X X) p l := by
  have z (A : Matrix (Fin n) (Fin n) Z) : (Aᵀ).submatrix X X=(A.submatrix X X)ᵀ := rfl
  rw [separate,separate,z,clear_restrict,z,
    clear_restrict]

theorem diag_restrict (X : Fin m ↪ Fin n) (l : List (Fin m)) (N : ℕ)
    (P : Matrix (Fin n) (Fin n) Z) :
    (Transport.diag N (l.map X) P).submatrix X X=Transport.diag N l (P.submatrix X X) := by
  induction l generalizing P with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons,Transport.diag,Transport.diag,ih,separate_restrict]

theorem active_restrict (X : Fin m ↪ Fin n) (B : Matrix (Fin m) (Fin m) ℤ) :
    (present X B).submatrix X X=Bridge.turn B := by
  ext i j : 1
  simp [present,Bridge.turn,Matrix.one_apply,spread,Matrix.mul_apply,inclusion,
    X.injective.eq_iff]

end WilliamsSSE.Paper.Transport
end
