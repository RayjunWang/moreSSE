import Paper.TransportMergePair

/-! # The induced map sends both new generators to their parent -/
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

theorem unused_marker (z : EmptySlot P q) (u : Model P a) :
    Marks.cols a (peg q)=0 := by
  have w : P*peg q=peg q := by
    have c := kills_col (fun i => (z.out i).2)
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at c
    exact c.symm
  rw [← w,cols_mul,u.kills]
  funext i
  simp [Marks.cols,Marks.ev]

theorem fork_mark (a : Access E a₀ P b) (z : EmptySlot P q) (ne : p ≠ q) :
    Marks.cols (Marks.cols b (cm (ints (merge p q)))) (transvection p q (-1:Z))=b := by
  rw [← cols_mul,(merge_rel ne).1,Delay.cols_sub,unused_marker z a.model,sub_zero,cols_id]

end WilliamsSSE.Paper.Transport
end
