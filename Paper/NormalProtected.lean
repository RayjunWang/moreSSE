import Paper.NormalTolerance

/-!
# One marked site per short orbit, with a further site at every longer length
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open Williams.PositiveDelay Williams.Components Bridge
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}

variable {p : Parameters t q m N l j h ν R₀ ρ}
  {X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U} {Y : Equipped X p.c}

/-- One slot for each true orbit through N. At a larger degree just
one slot is requested, including at the cutoff itself. -/
def Protected (A : Matrix (Fin m) (Fin m) ℕ) (N : ℕ) (i : Fin k) : Type :=
  if i.val+1 ≤ N then (Periods.wheel (i.val+1) A).Base else Unit

theorem Together.one_degree (d : Together T A B p Y) (i : Fin (2^p.T)) :
    ∃ f : Protected A N i → Stations X.L, Function.Injective f ∧
      ∀ a, markedList (2^p.T) X.x.D Y.i (f a) = Polynomial.X^(i.val+1) := by
  unfold Protected
  by_cases h : i.val+1 ≤ N
  · rw [if_pos h]
    obtain ⟨_,c,v⟩ := d.shortCycles (i.val+1) h
    rw [Periods.count_orbits,Nat.mul_comm (i.val+1)] at c
    have e : Fintype.card (Periods.wheel (i.val+1) A).Base =
        Fintype.card ↥(loopsAt X.x.D (i.val+1)) := by
      rw [Fintype.card_coe]
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) c
    let b := Fintype.equivOfCardEq e
    refine ⟨fun a => original (b a).val,?_,fun a => v _ (b a).property⟩
    intro a a' r
    apply b.injective
    exact Subtype.ext (Sum.inl.inj (Sum.inl.inj r))
  · rw [if_neg h]
    obtain ⟨a,b⟩ := d.laterCycles (i.val+1) (Nat.lt_of_not_le h) i.isLt
    exact ⟨fun _ => a,fun _ _ _ => Subsingleton.elim _ _,fun _ => b⟩

end WilliamsSSE.Paper.Normalization
end
