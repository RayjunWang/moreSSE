import Paper.TransportSignals

/-! # The literal identification preserves the lexicographic transversal and its phases -/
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

open Orbits Periods

theorem neutral_iso (u : Iso (wheel j₀ C₁) (wheel j₀ C₂)) (mono : StrictMono u.e)
    {G : Type} [AddCommGroup G] (a : Fin j₀ →+ G) (z : G) : u.cost a z = 0 := by
  let e : (wheel j₀ C₁).Base → (wheel j₀ C₂).Base := fun x =>
    ⟨u.e x.val,by
      intro i t
      rw [← u.comm,← u.comm]
      exact mono (x.property i t)⟩
  have l (x : (wheel j₀ C₁).Base) : u.perm x=e x := (wheel j₀ C₂).origin_base (e x)
  have f : StrictMono u.perm := by
    intro x y t
    rw [l,l]
    exact mono t
  have b (x : (wheel j₀ C₁).Base) : u.displacement x=0 := (wheel j₀ C₂).phase_base (e x)
  rw [Iso.cost,Iso.index,sign_ordered _ f,sum_eq_zero (fun x _ => b x),map_zero,zero_add]

def neutralMatch (f : ints C₁ = (Delay.companion H P).submatrix o o)
    (r : ints C₂ = (Delay.companion H Q).submatrix o o)
    (g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q)
    (w : N < K) : Plan.Match N C₁ C₂ :=
  fun i => (identical f r g (show i.val+1 < K by omega)).iso

theorem neutral_value (f : ints C₁ = (Delay.companion H P).submatrix o o)
    (r : ints C₂ = (Delay.companion H Q).submatrix o o)
    (g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q)
    (w : N < K) :
    (SG.plan N).value (neutralMatch f r g w)=0 := by
  apply sum_eq_zero
  intro i _
  apply neutral_iso
  intro x y h
  exact h

end WilliamsSSE.Paper.Transport
end
