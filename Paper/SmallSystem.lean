import Paper.SmallWord
import Paper.SmallBalance

/-! # Conditions on return data and passage to a common scalar endpoint -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}

structure Data (m : ℕ) (p : ℕ → ℕ) (s : Slot → Z)
    (S : ℕ → Matrix Slot Slot ℕ) (V : M2) (a : SG.Vector N) : Prop where
  word : Tagged V a
  read : Phase.Rail.Reads S (presentation V s)
  blank : ∀ n, m < n → S n = 0
  weight : ∀ n : Fin (m+1), ∀ i, ∑ j, S n.val i j = p (n.val+1)
  last : ∀ b, 0 < S m b b
  degree : Fits (m+1) V

structure Base (N m : ℕ) (p : ℕ → ℕ) (s : Slot → Z) (f : Z) : Prop where
  constant : f.coeff 0=1
  den : f=1-∑ i, s i
  start : Elementary.layer (source s) 0=1
  prim : PrimitiveGraph (Renewal.graph m p)
  bound : Theta.Bound f (SG.group (scalar m p) N)

theorem Data.lag (x : Data m p s S V a) :
    Lag (front m S) (scalar m p) (incidence m) (backward m S) (2*(m+1)) :=
  shift x.weight (erase x.read x.degree x.word.det)

theorem Data.primitive (x : Data m p s S V a) (b : Base N m p s f) :
    PrimitiveGraph (front m S) :=
  SmallGraphs.primitive x.weight (erase x.read x.degree x.word.det) x.last b.prim

theorem Data.group (x : Data m p s S V a) {A : Signed.Mat k k}
    (w : Subdivision.SSE (front m S) A) :
    SG.group A N = SG.group (scalar m p) N := by
  let e := (Fintype.equivFin (Deck m Slot)).symm
  obtain ⟨_,r⟩ := word_of_sse ((reorder e _).rev.join w)
  obtain ⟨_,_,h,_⟩ := Actions.inverse_word r
  have t := Corners.lag_change x.lag e (Equiv.refl _)
  rw [← SG.same_group h,SG.same_group t]
  rfl

theorem Data.price (x : Data m p s S V a) (b : Base N m p s f)
    {A : Signed.Mat k k} {B : Signed.Mat n n} {g : Fin k → Renewal.Space f}
    {y : Fin n → Renewal.Space f} (w : Subdivision.SSE (front m S) A)
    (u : Model (turn (ints A)) g) (v : Model (turn (ints B)) y)
    (t : Subdivision.SSE A B) :
    Bridge.price (SG.rule N) (ints A) (ints B) g y ∈ SG.group (scalar m p) N := by
  obtain ⟨_,r⟩ := word_of_sse t
  have e := Route.forward g r
  have h := e.model u
  have q := Phase.price_route u e N
  rw [x.group w] at q
  rw [price_add _ u h v]
  exact AddSubgroup.add_mem _ q (b.bound.same b.constant h v)

end WilliamsSSE.Paper.SmallGraphs
end

