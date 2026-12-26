import Paper.TransportPeel
import Paper.TransportMergeMark

/-! # A positive arrow realizing the split at a scalar pivot -/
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

theorem others (v : Isolated (reduce N) P p) (ne : p ≠ q) (i : Fin n) (w : i ≠ p) :
    reduce N (divideAt P p q x q i)=0 := by
  simp [divideAt,ne.symm,w,Matrix.one_apply,Ne.symm w,(v i (Ne.symm w)).1]

theorem fork_move (v : Isolated (reduce N) P p) (z : EmptySlot P q) (ne : p ≠ q)
    (u : Can P p p x) (e : Fin n ↪ ℕ) :
    Motion e P (fork P p q x) (root (e p) (e q) (-1:RingAt N))
      (root (e p) (e q) (-1)*root (e q) (e p) (reduce N ((1-P) p p-x))) := by
  have r := lift_row (divideAt P p q x) (tail_empty z ne q) ne (others v ne)
  have f := elementaryLift.basic ne (-1) N
  have g := f.mul r
  rw [map_neg,map_one] at f g
  have d : divideAt P p q x q p=(1-P) p p-x := by simp [divideAt,ne.symm]
  simp only [d] at g
  obtain ⟨l,ll,sl⟩ := f.2 e
  obtain ⟨w,rr,sr⟩ := g.2 e
  constructor
  intro M _ _ m E a₀ a t
  refine ⟨_,t.fork u z ne,⟨?_⟩⟩
  exact {
    L := transvection p q (-1:Z)
    D := transvection p q (-1:Z)*(1+peg q*divideAt P p q x)
    eqn := fork_pair z ne
    det := f.1
    det' := g.1
    act := fork_mark t z ne
    left := f.stable
    right := g.stable
    lhs := l
    rhs := w
    left_lift := ll
    right_lift := rr
    src := sl
    dst := sr }

end WilliamsSSE.Paper.Transport
end
