import Paper.TimeRoute

/-! # From the signed word to the pivot representative and its class -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Williams Williams.PositiveDelay WilliamsSSE.Bridge Transport Matrix Finset
open WilliamsSSE.Signed (Mat)
namespace Route
variable {N m r l : ℕ} {h : 0 < N} {M : Type} [AddCommGroup M] [Module Bridge.Z M]
  {F : Pivot.Z m m} {G : Pivot.Z l l} {D : Pivot.Z r r} {a₀ : Fin m → M}

theorem Runs.path {w : List Letter} (p : Runs F G w) (h : 0<N)
    (u : Model (Bridge.turn F) a₀) :
    ∃ c : Fin l → M, Path h M F G a₀ c (raw h w) (fees N w) := by
  induction p with
  | empty => exact ⟨_,Transport.Path.refl u⟩
  | fwd R S _ ih =>
    obtain ⟨c,r⟩ := ih (model_swap u)
    exact ⟨c,(Path.letter R S u).join r⟩
  | bwd R S _ ih =>
    obtain ⟨b,t⟩ := backwards h R S u
    obtain ⟨c,r⟩ := ih t.models.2
    exact ⟨c,t.join r⟩

def price (N : ℕ) (A : Mat m m) (B : Mat l l) (w : List Letter) : SG.Vector N :=
  if h : 0<N then endpoint h A - endpoint h B + raw h w else 0

theorem price_mod {A : Mat m m} {B : Mat l l} {w : List Letter}
    (p : Runs (ints A) (ints B) w) (N : ℕ) :
    price N A B w - fees N w ∈ SG.group A N := by
  unfold price
  split
  next h =>
    obtain ⟨_,t⟩ := p.path h (Bridge.canonical _)
    exact evaluation t
  next h =>
    have e : fees N w = 0 := funext fun i => (h (Nat.zero_lt_of_lt i.isLt)).elim
    simp [e]

theorem price_zero {A : Mat m m} {B : Mat l l} {w : List Letter}
    (p : Runs (ints A) (ints B) w) (N : ℕ) :
    price N A B w ∈ SG.group A N ↔ fees N w ∈ SG.group A N := by
  have e := price_mod p N
  constructor
  · intro r
    have u := (SG.group A N).sub_mem r e
    rwa [sub_sub_cancel] at u
  · intro r
    have u := (SG.group A N).add_mem e r
    rwa [sub_add_cancel] at u

end Route

end WilliamsSSE.Paper.Fast
end
