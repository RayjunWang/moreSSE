import Paper.FactorExpand

/-! # All signed comparison values between strongly equivalent endpoints vanish here -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [Semiring K]
open Williams.Components Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}

open Signed (Mat)
variable {A : Mat m m} {B : Mat n n} {g : Fin m → Renewal.Space (basePoly N)}
  {y : Fin n → Renewal.Space (basePoly N)} {H : ℕ}

theorem group_trivial (hn : 0 < N) (w : Subdivision.SSE (system a) A) :
    SG.group A N = ⊥ := by
  let e := (Fintype.equivFin (Size3 N)).symm
  obtain ⟨_,r⟩ := word_of_sse ((reorder e _).rev.join w)
  obtain ⟨_,_,h,_⟩ := Actions.inverse_word r
  have t := Corners.lag_change (shift a hn) e (Equiv.refl _)
  rw [← SG.same_group h,SG.same_group t]
  exact Renewal.no_observations (band hn) (by omega)

theorem free (hn : 0 < N) (w : Subdivision.SSE (system a) A)
    (u : Model (turn (ints A)) g) (v : Model (turn (ints B)) y)
    (p : Subdivision.SSE A B) : Bridge.price (SG.rule N) (ints A) (ints B) g y = 0 := by
  obtain ⟨_,t⟩ := word_of_sse p
  have e := Route.forward g t
  have s := e.model u
  have h := Phase.price_route u e N
  rw [group_trivial a hn w,AddSubgroup.mem_bot] at h
  rw [price_add _ u s v,h,same_price hn s v,zero_add]

open Delay

theorem compare_zero (b : SG.Vector N) (hn : 0 < N)
    (t : Subdivision.SSE (system a) (system b))
    (ha : Fits H (diagram a)) (hb : Fits H (diagram b)) (o : Fin m ≃ Site H Slot) :
    Stack.toll N o (diagram a) (diagram b) (named a) (named b) = 0 := by
  obtain ⟨A,p,e⟩ := enlarged a hn ha o
  obtain ⟨B,q,l⟩ := enlarged b hn hb o
  have u := Calm.numbered (Delay.model ha (record a).1) o
  have v := Calm.numbered (Delay.model hb (record b).1) o
  rw [← e] at u
  rw [← l] at v
  have z := free a hn p u v (p.rev.join (t.join q))
  rw [e,l] at z
  exact z

end WilliamsSSE.Paper.Factorial
end
