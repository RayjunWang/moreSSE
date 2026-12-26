import Paper.RationalLevels

/-!
# An injective integral map into the stable rational subspace
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix Module
open WilliamsSSE.Signed (Mat)
open scoped TensorProduct
variable {m n k : ℕ} {A : Mat m m} {B : Mat n n}

def stableAt (A : Mat m m) (i : ℕ) : Column m →ₗ[ℤ] stableRange A :=
  ((slideBack A i).toLinearMap.restrictScalars ℤ).comp
    (((projectStable A).restrictScalars ℤ).comp (rationalVector m))

theorem stableAt_eval (A : Mat m m) (i : ℕ) (v : Column m) :
    stableAt A i v = slideBack A i (projectStable A (rationalVector m v)) := rfl

theorem stableAt_raise (A : Mat m m) (i j : ℕ) (v : Column m) :
    stableAt A (i+j) (ints (A^j) *ᵥ v) = stableAt A i v := by
  induction j with
  | zero => simp [ints]
  | succ j ih =>
    rw [← ih,stableAt_eval,stableAt_eval,Nat.add_succ,pow_succ',ints_mul,← mulVec_mulVec,
      ← clock_cast,← clock_project,slideBack_cancel]

def stableEmbedding (A : Mat m m) : D A →ₗ[ℤ] stableRange A :=
  Module.DirectLimit.lift ℤ ℕ _ (bond A) (stableAt A) (by
    intro i j h v
    simpa only [Nat.add_sub_of_le h,bond,toLin'_apply] using stableAt_raise A i (j-i) v)

theorem stable_level (A : Mat m m) (i : ℕ) (v : Column m) :
    stableEmbedding A (atLevel A i v) = stableAt A i v :=
  Module.DirectLimit.lift_of _ _ _

theorem stable_time (A : Mat m m) (v : D A) :
    stableEmbedding A (time A v) = (stableClock A).symm (stableEmbedding A v) := by
  obtain ⟨i,a,rfl⟩ := represent v
  rw [time_at,stable_level,stable_level,stableAt_eval,stableAt_eval,slideBack_next]

theorem stable_inj (A : Mat m m) : Function.Injective (stableEmbedding A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨i,v,rfl⟩ := represent z
  intro e
  rw [stable_level,stableAt_eval] at e
  have h := (slideBack A i).injective (e.trans (map_zero _).symm)
  have c := congrArg Subtype.val h
  change (rationalClock A ^ m) (rationalVector m v) = 0 at c
  rw [clock_power] at c
  have p := vector_inj m (c.trans (map_zero _).symm)
  rw [← raise_by i m,p,map_zero]

end WilliamsSSE.Paper.Stationary
end
