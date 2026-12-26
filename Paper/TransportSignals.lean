import Paper.TransportDepth

/-! # The two companion systems have exactly the same short labelled signals -/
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

omit [NeZero j₀] in
theorem lane_equal (g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q)
    {u : ℤ} (v : -(j₀:ℤ) < u) (w : j₀ < K) :
    Delay.lane P u=Delay.lane Q u := by
  rw [Delay.lane,Delay.lane]
  split
  · congr 1
    ext i j
    exact reduce_coeff (congrFun (congrFun g i) j) (by omega)
  rfl

theorem same_signal (f : ints C₁ = (Delay.companion H P).submatrix o o)
    (r : ints C₂ = (Delay.companion H Q).submatrix o o)
    (g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q)
    (w : j₀ < K) (x : Periods.Point j₀ C₁) :
    Periods.Fits C₂ x.val := by
  intro i
  have v := periodic_height (fun j => height (o (x.val j).1)) (height_next f x) i
  have t : ints C₁ (x.val i).1 (x.val (i+1)).1=ints C₂ (x.val i).1 (x.val (i+1)).1 := by
    rw [f,r,submatrix_apply,submatrix_apply,companion_entry,companion_entry,lane_equal g v w]
  have u : C₁ (x.val i).1 (x.val (i+1)).1=C₂ (x.val i).1 (x.val (i+1)).1 :=
    Nat.cast_injective (R:=ℤ) t
  rw [← u]
  exact x.property i

def identical (f : ints C₁ = (Delay.companion H P).submatrix o o)
    (r : ints C₂ = (Delay.companion H Q).submatrix o o)
    (g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q)
    (w : j₀ < K) : Periods.Transport j₀ C₁ C₂ where
  functor :=
    { toFun := fun x => ⟨x.val,same_signal f r g w x⟩
      invFun := fun x => ⟨x.val,same_signal r f g.symm w x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  comm := fun _ _ => rfl

end WilliamsSSE.Paper.Transport
end
