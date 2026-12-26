import Paper.LowComponents

/-! # Ordering rotations of a list of two or three letters -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}

variable {X : Type} [LinearOrder X]

theorem rank_first [NeZero d] {x y : Fin d → X} {t u : Fin d} (a : x t < y u) :
    rank x t < rank y u :=
  ⟨0,fun _ e => (Fin.not_lt_zero _ e).elim,by change x (0+t) < y (0+u); simpa⟩

theorem rank_second [NeZero d] {x y : Fin d → X} {t u : Fin d} (p : 1 < d)
    (a : x t=y u) (b : x (t+1) < y (u+1)) : rank x t < rank y u := by
  refine ⟨1,?_,by change x (1+t) < y (1+u); simpa only [add_comm (1:Fin d)] using b⟩
  intro i v
  have e : i=0 := by
    rw [Fin.lt_def,Fin.val_one',Nat.mod_eq_of_lt p] at v
    exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v))
  change x (i+t) = y (i+u)
  simpa only [e,zero_add] using a

theorem rank_le [NeZero d] {x : Fin d → X} {t u : Fin d}
    (a : rank x t < rank x u) : x t ≤ x u :=
  le_of_not_gt fun b => a.not_gt (rank_first b)

theorem least_one (x : Fin 1 → X) : Least x 0 :=
  fun _ h => (h (Subsingleton.elim _ _)).elim

theorem rank_one {x y : Fin 1 → X} :
    rank x 0 < rank y 0 ↔ x 0 < y 0 := by
  refine ⟨?_,rank_first⟩
  rintro ⟨i,_,a⟩
  exact (Subsingleton.elim (i+0) 0) ▸ a

omit [LinearOrder X] in
theorem rank_const [NeZero d] {x : Fin d → X} {t u : Fin d} (a : ∀ i, x i=x t) :
    rank x t = rank x u :=
  congrArg toLex (funext fun _ => (a _).trans (a _).symm)

theorem least_two (x : Fin 2 → X) (i : Fin 2) :
    Least (rank x) i ↔ x i < x (i+1) := by
  have t : i+1 ≠ i := by omega
  have c (j : Fin 2) : j=i ∨ j=i+1 := by omega
  constructor
  · intro q
    have p := q _ t
    apply (rank_le p).lt_of_ne
    intro e
    exact p.ne (rank_const fun j => by rcases c j with rfl|rfl <;> simp [e.symm])
  · intro e j h
    rw [(c j).resolve_left h]
    exact rank_first e

end WilliamsSSE.Paper.LowPeriods
end
