import Paper.TransportMatch

/-! # Matching the two normalized companions at a common height -/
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
open Orbits Periods WilliamsSSE.Rotation WilliamsSSE.Detection
variable {π π' : Plan.Match N J E}

def AtHeight (E : Mat m m) (J : Mat d d) (a₀ : Fin m → M) (b₀ : Fin d → M)
    (P Q : Matrix (Fin n) (Fin n) Z) (a b : Fin n → M) {K : ℕ}
    (g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q) (t : N < K)
    (π : Plan.Match N J E) (H : ℕ) : Prop :=
  ∃ (l : ℕ) (o : Fin l ≃ Site H (Fin n)) (C₁ C₂ : Mat l l)
    (i : ints C₁=(Delay.companion H P).submatrix o o)
    (j : ints C₂=(Delay.companion H Q).submatrix o o)
    (u : Moves E C₁) (v : Moves J C₂),
    Follows E C₁ a₀ (Delay.labels H a ∘ o) u ∧
    Follows J C₂ b₀ (Delay.labels H b ∘ o) v ∧
    π=combine u v (neutralMatch i j g t)

theorem Access.matches (p : Access E a₀ P a) (q : Access J b₀ Q b)
    (g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q) (t : N < K) :
    ∃ π, ∃ᶠ H in atTop, AtHeight E J a₀ b₀ P Q a b g t π H := by
  have := finite_match J E N
  apply frequently_exists.mp
  obtain ⟨l,c⟩ := fits p.aug
  obtain ⟨m,d⟩ := fits q.aug
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop l,eventually_ge_atTop m] with H x y
  let o := (Fintype.equivFin (Site H (Fin n))).symm
  obtain ⟨C,i,f⟩ := p.companion (c.mono x) o
  obtain ⟨D,j,r⟩ := q.companion (d.mono y) o
  obtain ⟨u,h⟩ := realize f
  obtain ⟨v,k⟩ := realize r
  exact ⟨_,_,o,C,D,i,j,u,v,h,k,rfl⟩

end WilliamsSSE.Paper.Transport
end
