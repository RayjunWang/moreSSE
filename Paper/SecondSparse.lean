import Paper.SecondEvaluate

/-! # A trace certificate for absence of ambiguity at the second level -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Second
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.PositiveDelay Williams.StationaryTriangles
open Residues Symbols Layers Scan Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n l k : ℕ} {x y : RingAt 2} {A : Matrix (Fin n) (Fin l) ℤ}
  {B : Matrix (Fin l) (Fin n) ℤ} {F : Scan.Board l 2}
variable {i u : Fin n} {j q : Fin l}
open Signed Periods Streams
variable {E : Mat n n} {J : Mat l l}

structure Sparse (E : Mat n n) : Prop where
  fixed : E.trace ≤ 1
  double : (E^2).trace=E.trace

theorem fixed_points (E : Mat n n) : count 1 E = E.trace := by
  rw [← exact_count]
  have e := trace_eq_sum E 1
  simpa using e.symm

theorem Sparse.none (u : Sparse E) : count 2 E=0 := by
  have e := trace_eq_sum E 2
  rw [u.double,show Nat.divisors 2={1,2} by decide,
    sum_pair (by decide),exact_count,exact_count,fixed_points] at e
  omega

theorem Sparse.trivial (u : Sparse E) : SG.group E 2=⊥ := by
  refine bot_unique ((AddSubgroup.closure_le _).mpr ?_)
  rintro v ⟨i,y⟩
  change v=0
  change Fin 2 at i
  fin_cases i
  · change (SG.plan 2).allowed E 1 v at y
    rcases y with ⟨_,a,rfl⟩|⟨a,_⟩
    · rw [Subsingleton.elim a 0,map_zero]
    rw [fixed_points] at a
    exact (not_lt.mpr u.fixed a).elim
  change (SG.plan 2).allowed E 2 v at y
  simp [Plan.allowed,u.none] at y

theorem Sparse.detect (u : Sparse E) (l : A*B=ints E) (r : B*A=ints J) :
    read ((SG.rule 2).cost A B) = (evaluate A B:Bit) := by
  have p := Transport.Path.letter (h:=h2) A B (Bridge.canonical (Bridge.turn (A*B)))
  rw [l,r] at p
  have e := Transport.evaluation p
  rw [endpoint_zero,endpoint_zero,sub_zero,zero_add,u.trivial,
    AddSubgroup.mem_bot,sub_eq_zero] at e
  exact (congrArg read e.symm).trans (arithmetic A B)

end WilliamsSSE.Paper.Second
end
