import Paper.TransportRetain

/-! # Removing the first edge of a schedule -/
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

def takeLoop (N : ℕ) (P : Matrix (Fin n) (Fin n) Z) (p q : Fin n) (d : ℕ) :=
  Transport.detach N P p q ((Polynomial.X:Z)^d)

theorem empty_start (v : Quiet h P) (w : spare k e)
    (b : Lengths h d₀ (reduce N (P p p)) []) :
    reduce N (P p p)=1 ∧ pivot N k e P p = 1 := by
  have t : reduce N (P p p)=1 := by simpa using b.product
  have z : reduce N (P p p)=↑(1:(RingAt N)ˣ) := t
  rw [pivot_as h v.valid z,tor_one (w p)]
  exact ⟨t,rfl⟩

theorem schedule_step (v : Quiet h P) (w : spare k e) (z : EmptySlot P q)
    (ne : p ≠ q) (b : Lengths h d₀ (reduce N (P p p)) (d::g)) :
    let D := Transport.takeLoop N P p q d
    Quiet h D ∧ reduce N (D p p)=↑(zeta h d) ∧
      Lengths h d (reduce N (D q q)) g ∧
      Pass e [p,q] P D (pivot N k e P p)
        (tor (e p) k (zeta h d) * pivot N k e D q) := by
  generalize val : reduce N (P p p)=a at b
  cases b with
  | @cons _ _ a _ _ t _ pick tail =>
    have u : Can P p p ((Polynomial.X:Z)^d) := by
      refine ⟨Edge.power t,(legal.mp v.valid p p).minus t ?_⟩
      rw [Matrix.sub_apply,Matrix.one_apply,if_pos rfl]
      exact pick _ val
    have y : (zeta h d:RingAt N)=1-reduce N ((Polynomial.X:Z)^d) := by
      rw [zeta_val h t,map_pow];rfl
    obtain ⟨j,r⟩ := fork_pass h v.valid u (v.all p) z ne (w p) (w q) y
    have p₁ := detach_residue h v.valid u ne y
    rw [p₁] at val
    have b' : reduce N (Transport.takeLoop N P p q d q q)=a :=
      (zeta h d).isUnit.mul_left_cancel val
    refine ⟨⟨j,detach_all h v.valid v.all u ne⟩,?_,?_,r⟩
    · rw [Transport.takeLoop,detach_first ne,map_sub,map_one,y]
    rw [b']
    exact tail

end WilliamsSSE.Paper.Transport
end
