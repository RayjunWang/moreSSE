import Paper.SmallLists
import Paper.SecondSparse

/-! # Primitivity and the period tail via an interval of available lengths -/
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
variable {l : List ℕ} {c : PairTable}
open Periods

theorem monotone {A B : Signed.Mat m m} (h : ∀ i j, A i j ≤ B i j) (n : ℕ) (i j : Fin m) :
    (A^n) i j ≤ (B^n) i j := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul (ih i k) (h k j)

theorem keep {A B : Signed.Mat m m} (h : ∀ i j, A i j ≤ B i j)
    (q : PrimitiveGraph A) (r : SG.Tail A N) :
    PrimitiveGraph B ∧ SG.Tail B N := by
  obtain ⟨e,n,z,t⟩ := q
  refine ⟨⟨e,n,z,fun i j => (lt_of_lt_of_le (Nat.pos_of_ne_zero (t i j))
    (monotone h n i j)).ne'⟩,?_⟩
  intro d _ hd
  obtain ⟨⟨⟨⟨x,w⟩,l⟩⟩,_⟩ := Nat.card_pos_iff.mp (r d hd)
  have a : Periods.Fits B x := fun i => lt_of_lt_of_le (w i) (h _ _)
  exact Nat.card_pos_iff.mpr ⟨⟨⟨⟨x,a⟩,l⟩⟩,inferInstance⟩

theorem suffix (d : 0 < N+1) (a : N+1+(N+1) ≤ m+2)
    (t : ∀ r, N+1 ≤ r → r ≤ m+1 → 2 ≤ p r) :
    PrimitiveGraph (Renewal.graph m p) ∧ SG.Tail (Renewal.graph m p) N := by
  let q (i : ℕ) := if N+1 ≤ i then p i else 0
  have b : Renewal.Band (N+1) m q :=
    ⟨d,a,fun r u => if_neg (not_le.mpr u),fun r e u => by simp only [q,if_pos e];exact t r e u⟩
  refine keep ?_ (Renewal.primitive b) (Renewal.tail b)
  intro i j
  by_cases w : j=0
  · subst j
    rw [Renewal.back,Renewal.back]
    dsimp only [q]
    split <;> simp
  simp [Renewal.graph,w]

theorem band9 : Renewal.Band 3 8 (weight nine) := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro i a
    interval_cases i <;> decide +kernel
  intro i a b
  interval_cases i <;> decide +kernel

theorem band10 :
    PrimitiveGraph (Renewal.graph 9 (weight ten)) ∧ SG.Tail (Renewal.graph 9 (weight ten)) 3 := by
  apply suffix (by decide) (by decide)
  intro i a b
  interval_cases i <;> decide +kernel

theorem short10 :
    count 1 (Renewal.graph 9 (weight ten)) = 0 ∧
    count 2 (Renewal.graph 9 (weight ten)) = 84 ∧
    count 3 (Renewal.graph 9 (weight ten)) = 0 := by
  let A := Renewal.graph 9 (weight ten)
  have v : count 1 A = 0 := by rw [Second.fixed_points]; unfold A; decide +kernel
  have t : (A^2).trace = 84 := by unfold A; decide +kernel
  have r : (A^3).trace = 0 := by unfold A; decide +kernel
  rw [Streams.trace_eq_sum,show Nat.divisors 2={1,2} by decide,Finset.sum_pair (by decide),
    Streams.exact_count,Streams.exact_count,v] at t
  rw [Streams.trace_eq_sum,show Nat.divisors 3={1,3} by decide,Finset.sum_pair (by decide),
    Streams.exact_count,Streams.exact_count,v] at r
  exact ⟨v,show count 2 A=84 by omega,show count 3 A=0 by omega⟩

end WilliamsSSE.Paper.SmallGraphs
end

