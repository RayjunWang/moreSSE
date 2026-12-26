import Paper.TransportNeutral
import Paper.Delayed

/-! # Each positive route has an actual labelled realization with its intrinsic price -/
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
open scoped Fin.CommRing Fin.NatCast
variable {H : ℕ} {C₁ C₂ : Mat l l} {o : Fin l ≃ Site H (Fin n)}
  {g₁ g₂ : Fin l → M} {j₀ : ℕ} [NeZero j₀]

open Periods Decoration

def Follows (E : Mat m m) (J : Mat d d) (a₀ : Fin m → M) (b₀ : Fin d → M)
    (u : Moves E J) :=
  ∃ k R, Delayed E J k R u ∧ (Polynomial.X:Z)^k • Marks.cols a₀ (cm (ints R))=b₀

theorem realize (x : Route E J a₀ b₀) : ∃ u, Follows E J a₀ b₀ u := by
  obtain ⟨k,R,w,f⟩ := x
  obtain ⟨u,g⟩ := realize_word w k
  exact ⟨u,k,R,g,f⟩

theorem Follows.value {u : Moves E J} (f : Follows E J a₀ b₀ u)
    (d : Model (Bridge.turn (ints E)) a₀) (N : ℕ) :
    Bridge.price (SG.rule N) (ints E) (ints J) a₀ b₀=(SG.plan N).value (inspect N u) := by
  obtain ⟨k,R,l,r⟩ := f
  have z := Raw.price l N
  have e : Bridge.tick (SG.rule N) (ints E) = Stationary.timeValue E N := by
    rw [Bridge.tick,Stationary.timeValue,show ints (1 : Mat _ _)=1 from
      Matrix.map_one _ (map_zero _) (map_one _)]
  have y : Charge (SG.rule N) (ints E) (ints J) a₀ b₀ ((SG.plan N).value (inspect N u)) := by
    refine ⟨k,ints R,?_,r⟩
    rw [inspect_price,e,Stationary.time_equal z,← clock_price,← Plan.comp]
    exact z
  exact y.price_eq d

end WilliamsSSE.Paper.Transport
end
