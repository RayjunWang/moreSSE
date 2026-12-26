import Paper.SharpShift

/-! # Passing from changes of a single multiplicity to all multiplicities -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sharp
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open WilliamsSSE.LocalTest WilliamsSSE.Differences Williams.StationaryTriangles
open LowPeriods
variable {j L h k : ℕ}

variable [NeZero j]

theorem all_entries (a : Sufficient j L) {f : Mat m n → Fin j}
    (lo : ∀ P u, Small (j+1) (fun x => f (vary P u x))) (P Q : Mat m n)
    (e : ∀ i j, P i j ≡ Q i j [MOD L]) : f P = f Q := by
  suffices hh : ∀ (s : Finset (Fin m × Fin n)) (M : Mat m n),
      (∀ i j, M i j ≡ Q i j [MOD L]) →
      (∀ i j, (i,j) ∉ s → M i j = Q i j) → f M = f Q by
    exact hh univ P e (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro M _ eq
    exact congrArg f (Matrix.ext fun i j => eq i j (notMem_empty _))
  | @insert u s _ ih =>
    intro M E eq
    let N := vary M u (Q u.1 u.2)
    have he : f M = f N := by
      have aa := same_remainder a (lo M u) (M u.1 u.2)
      have b := same_remainder a (lo M u) (Q u.1 u.2)
      rw [reset,show M u.1 u.2 % _ = Q u.1 u.2 % _ from E _ _] at aa
      exact aa.symm.trans b
    refine he.trans (ih N ?_ ?_)
    · intro i j
      by_cases hi : (i,j) = u
      · subst u
        simp [N,vary,Nat.ModEq]
      · simpa only [N,vary,Matrix.of_apply,if_neg hi] using E i j
    · intro i j hx
      by_cases hi : (i,j) = u
      · subst u
        simp [N,vary]
      · simpa only [N,vary,Matrix.of_apply,if_neg hi] using eq i j (by simp [hi,hx])

theorem weight_entries (a : Sufficient j L) {I : Type} [Fintype I] [DecidableEq I]
    (w : Weight I (Fin j)) (b : Fintype.card I ≤ j) {P' : Mat m n} {Q' : Mat n m}
    (x : ∀ i k, P i k ≡ P' i k [MOD L]) (y : ∀ k i, Q k i ≡ Q' k i [MOD L]) :
    total w P Q = total w P' Q' := by
  have h := Patterns.edges (h:=j+1) w (Nat.lt_succ_of_le b)
  exact (all_entries a (f:=fun M => total w M Q) (fun M => h.first M Q) P P' x).trans
    (all_entries a (f:=fun M => total w P' M) (h.last P') Q Q' y)

end WilliamsSSE.Paper.Sharp
end
