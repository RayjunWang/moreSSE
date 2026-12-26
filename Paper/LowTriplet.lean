import Paper.LowRanks

/-! # Detecting the least rotation of a triple -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}

variable {X : Type} [LinearOrder X]

theorem least_cycle (x : Fin 3 → X) {i j k : Fin 3}
    (p : i+1=j) (q : j+1=k) (r : k+1=i) :
    Least (rank x) i ↔ x i ≤ x j ∧ x i < x k := by
  have a : j≠i := by omega
  have b : k≠i := by omega
  have cases (u : Fin 3) : u=i ∨ u=j ∨ u=k := by omega
  constructor
  · intro h
    have f := rank_le (h _ a)
    have g := h _ b
    refine ⟨f,(rank_le g).lt_of_ne ?_⟩
    intro e
    rcases f.eq_or_lt with t|t
    · apply g.ne
      apply rank_const
      intro u
      rcases cases u with w|w|w
      · rw [w]
      · rw [w,t]
      · rw [w,e]
    exact g.not_gt (rank_second (by decide) e.symm (by rw [r,p];exact t))
  · rintro ⟨f,g⟩ u t
    rcases (cases u).resolve_left t with w|w
    · subst u
      exact f.eq_or_lt.elim
        (fun e => rank_second (by decide) e (by rw [p,q,← e];exact g)) rank_first
    · subst u;exact rank_first g

theorem least0 (x : Fin 3 → X) : Least (rank x) 0 ↔ x 0 ≤ x 1 ∧ x 0 < x 2 :=
  least_cycle x rfl rfl rfl

theorem least1 (x : Fin 3 → X) : Least (rank x) 1 ↔ x 1 ≤ x 2 ∧ x 1 < x 0 :=
  least_cycle x rfl rfl rfl

theorem least2 (x : Fin 3 → X) : Least (rank x) 2 ↔ x 2 ≤ x 0 ∧ x 2 < x 1 :=
  least_cycle x rfl rfl rfl

end WilliamsSSE.Paper.LowPeriods
end
