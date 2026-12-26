import Paper.TransportInitial

/-! # Inserting isolated vertices does not change the named graph -/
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

def place (X : Fin m ↪ Fin n) : Mat n m :=
  Matrix.of fun i j => if X j=i then 1 else 0

theorem select_place (X : Fin m ↪ Fin n) : (place X)ᵀ * place X=1 := by
  ext i j
  simp [Matrix.mul_apply,place,X.injective.eq_iff,Matrix.one_apply,eq_comm]

theorem place_cast (X : Fin m ↪ Fin n) :
    cm (ints (place X)) = inclusion (R:=Z) X := by
  ext i j : 1
  simp [cm,ints,place,inclusion,apply_ite]

theorem place_transpose (X : Fin m ↪ Fin n) :
    cm (ints (place X)ᵀ)=(inclusion (R:=Z) X)ᵀ := by
  rw [← place_cast]
  rfl

theorem pad (X : Fin m ↪ Fin n) (x : Model (Bridge.turn (ints E)) a₀) :
    Access E a₀ (present X (ints E)) (names X a₀) := by
  let J := (place X * E) * (place X)ᵀ
  have z : Action.Word E J (place X)ᵀ := by
    apply Action.Word.step _ (place X * E) _ rfl
    rw [← Matrix.mul_assoc,select_place,Matrix.one_mul]
  have w := Route.forward a₀ z
  rw [place_transpose] at w
  have u : Bridge.turn (ints J) = present X (ints E) := by
    rw [Bridge.turn,present,spread_scale,spread]
    unfold J
    rw [ints_mul,ints_mul,cm_mul,cm_mul,place_cast,place_transpose]
  rw [← u]
  exact Access.starting x w

end WilliamsSSE.Paper.Transport
end
