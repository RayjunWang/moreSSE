import Paper.FactorFree

/-! # Different labels give different unmarked strong classes -/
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
open Filter Delay

theorem separate (b : SG.Vector N) (hn : 0 < N)
    (t : Subdivision.SSE (system a) (system b)) : a = b := by
  have readLabel (z : SG.Vector N) := triple_toll z hn (start_based N) (start_model N)
    (record z).1 (relation z) (record z).2
  obtain ⟨M,hM⟩ := Delay.fits (start_based N)
  obtain ⟨H,⟨u,v⟩,r,s⟩ := ((readLabel a |>.and (readLabel b)).and
    ((eventually_ge_atTop M).and (eventually_ge_atTop (span N+1)))).exists
  let o := (Fintype.equivFin (Site H Slot)).symm
  have h := (fits a hn).mono s
  have g := (fits b hn).mono s
  have w := Detection.toll_sub N o (hM.mono r) h g (start_model N) (record a).1 (record b).1
  rw [u o,v o,compare_zero a b hn t h g o,add_zero] at w
  exact w.symm

def slotNumbers : Slot ≃ Fin 3 :=
  ((Equiv.refl (Fin 2)).sumCongr
    (show Unit ≃ Fin 1 from ⟨fun _ => 0,fun _ => (),by intro i; rfl,
      fun _ => Subsingleton.elim _ _⟩)).trans finSumFinEquiv

def numbers (N : ℕ) : Fin ((span N+1)*3) ≃ Size3 N :=
  ((Equiv.prodCongr (Equiv.refl _) slotNumbers).trans finProdFinEquiv).symm
def representative : Square :=
  ⟨_,(system a).submatrix (numbers N) (numbers N)⟩
def source (N : ℕ) : Square := ⟨_,baseGraph N⟩

def forward (N : ℕ) := (common N).submatrix (numbers N) (Equiv.refl _)
def reverse := (backward a).submatrix (Equiv.refl _) (numbers N)

theorem numbered_lag (hn : 0 < N) :
    Lag (representative a).2 (source N).2 (forward N) (reverse a) (lag N) :=
  Corners.lag_change (shift a hn) (numbers N) (Equiv.refl _)

theorem distinct (b : SG.Vector N) (hn : 0 < N)
    (p : WilliamsSSE.SSE (representative a) (representative b)) : a = b :=
  separate a b hn ((reorder (numbers N) (system a)).join
    (((finite_chain _ _).mp p).join (reorder (numbers N) (system b)).rev))

theorem dimension (hn : 0 < N) : (representative a).1 = 18*N := by
  change (span N+1)*3 = 18*N
  rw [order hn]
  omega

end WilliamsSSE.Paper.Factorial
end
