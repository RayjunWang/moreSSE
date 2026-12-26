import Paper.TransportDurations
import Paper.TransportDiagonal

/-! # A new vertex for all but one set of departures -/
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
variable {A₀ D₀ : Mat n n} {F₀ F₁ F₂ : ℕ → Mat n n}
  {B₀ B₁ B₂ : Matrix (Fin n) (Fin n) Z}

def divideAt (P : Matrix (Fin n) (Fin n) Z) (p q : Fin n) (x : Z) :=
  Matrix.of fun i j =>
    if i=p then (if j=p then x else 0)
    else if i=q then (1-P) p j - (if j=p then x else 0)
    else (1-P) i j

def fork (P : Matrix (Fin n) (Fin n) Z) (p q : Fin n) (x : Z) :=
  1-Matrix.of fun i j => divideAt P p q x i (if j=q then p else j)

def merge (p q : Fin n) : Mat n n :=
  Matrix.of fun i j => if i=(if j=q then p else j) then 1 else 0

def copyAt (q : Fin n) (D : Matrix (Fin n) (Fin n) Z) :=
  Matrix.of fun i j => if i=q then D q j else 0

theorem EmptySlot.out (a : EmptySlot P q) (i : Fin n) :
    (1-P) q i=0 ∧ (1-P) i q=0 := by
  by_cases z : i=q
  · subst i
    simp [a.2]
  have s := a.1 i (Ne.symm z)
  change P q i=0 ∧ P i q=0 at s
  simp [s.1,s.2,z,Ne.symm z]

theorem tail_empty (a : EmptySlot P q) (ne : p ≠ q) (i : Fin n) :
    divideAt P p q x i q=0 := by
  simp only [divideAt,Matrix.of_apply,if_neg ne.symm,sub_zero,(a.out p).2,(a.out i).2,ite_self]

theorem divide_edges (v : Valid (castM P)) (u : Can P p p x) (q : Fin n)
    (i j : Fin n) : Edge (divideAt P p q x i j) := by
  unfold divideAt
  rw [Matrix.of_apply]
  split
  · split
    · exact u.1
    exact Edge.zero
  split
  · split
    · subst j
      exact u.2
    rw [sub_zero]
    exact legal.mp v _ _
  exact legal.mp v _ _

theorem fork_valid (v : Valid (castM P)) (u : Can P p p x) (q : Fin n) :
    Valid (castM (fork P p q x)) := by
  rw [legal,fork,sub_sub_cancel]
  exact fun i j => divide_edges v u q i _

end WilliamsSSE.Paper.Transport
end
