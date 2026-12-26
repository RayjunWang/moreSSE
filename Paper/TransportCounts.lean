import Paper.TransportCorrect

/-! # Equality of the allowed groups follows already from a common column model -/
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

open Periods Streams

theorem equal_traces (x : Model (Bridge.turn (ints E)) a₀)
    (y : Model (Bridge.turn (ints J)) b₀) (d : ℕ) [NeZero d] :
    trace (E^d) = trace (J^d) := by
  obtain ⟨_,_,p,_⟩ := charged (SG.rule 1) x y
  obtain _|d := d
  · exact (NeZero.ne 0 rfl).elim
  have t := trace_chain p d
  rw [← ints_pow,← ints_pow] at t
  have q {r : ℕ} (A : Mat r r) : trace (ints A) = (↑(trace A) : ℤ) := by
    simp [ints,Matrix.trace]
  rw [q,q] at t
  exact Int.ofNat_injective t

theorem exact_points (x : Model (Bridge.turn (ints E)) a₀)
    (y : Model (Bridge.turn (ints J)) b₀) (d : ℕ) (hd : 0 < d) :
    (exacts E d).card = (exacts J d).card := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    let : NeZero d := ⟨ne_of_gt hd⟩
    have t := equal_traces x y d
    have z := Nat.mem_divisors_self d (NeZero.ne d)
    let g {r : ℕ} (A : Mat r r) (i : ℕ) := (exacts A i).card
    have l : ∑ i ∈ d.divisors.erase d, g E i = ∑ i ∈ d.divisors.erase d, g J i := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨ne,u⟩ := mem_erase.mp hi
      exact ih i ((Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors u)).lt_of_ne ne)
        (Nat.pos_of_mem_divisors u)
    rw [trace_eq_sum,trace_eq_sum,← add_sum_erase _ (g E) z,← add_sum_erase _ (g J) z,l] at t
    exact Nat.add_right_cancel t

theorem equal_groups (x : Model (Bridge.turn (ints E)) a₀)
    (y : Model (Bridge.turn (ints J)) b₀) (N : ℕ) : SG.group E N = SG.group J N := by
  have t (j : ℕ) [NeZero j] : count j E = count j J := by
    rw [← exact_count,← exact_count]
    exact exact_points x y j (NeZero.pos j)
  have l (j : ℕ) [NeZero j] (v : SG.Vector N) :
      (SG.plan N).allowed E j v ↔ (SG.plan N).allowed J j v := by
    unfold Plan.allowed
    rw [t j]
  simp only [SG.group,Plan.subgroup,l]

end WilliamsSSE.Paper.Transport
end
