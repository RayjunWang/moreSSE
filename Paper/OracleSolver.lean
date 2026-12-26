import Paper.OracleTotal

/-! # A named computable solver for row-major word certificates -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Recognize
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open Signed LocalTest Tables Matrix Finset
variable {m n r k d b : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m}

open Checks

/-- Computability is extensional. The signed-table algorithm recognizes the same
language as the independent semidecision argument in the main development. -/
theorem computable : Computable algorithm := by
  obtain ⟨b,h,e⟩ := ComputablePred.computable_iff.mp strongShiftEquivalence_decision
  have eq : algorithm = b := by
    funext p
    have v := (algorithm_iff p).trans (Iff.of_eq (congrFun e p))
    cases x : algorithm p <;> cases y : b p <;> simp_all
  exact eq.symm ▸ h

theorem found (p : Input) : ∃ n, Checks.ready algorithm p n = true := by
  cases y : algorithm p with
  | false => exact ⟨0,by simp [Checks.ready,y]⟩
  | true =>
    obtain ⟨w,h⟩ := (valid_iff_sse _ _).mpr ((algorithm_iff p).mp y)
    exact ⟨Encodable.encode w,by simp [Checks.ready,y,candidate_encode,accepts_iff,h]⟩

def pick (p : Input) := candidate (Nat.find (found p))

def solve (p : Input) : Option WilliamsSSE.Word :=
  cond (algorithm p) (some (pick p)) none

theorem solver :
    Computable solve ∧ ∀ p, ((solve p).isSome = true ↔ SSE (decode p.1) (decode p.2)) ∧
      ∀ w, solve p = some w → ValidWord (decode p.1) (decode p.2) w := by
  have hpick : Computable pick :=
    candidate_prim.to_comp.comp (Computable.find (P:=fun p n => Checks.ready algorithm p n = true)
      (ready_computable computable) found)
  refine ⟨Computable.cond computable (Computable.option_some.comp hpick) (Computable.const none),
    fun p => ⟨?_,?_⟩⟩
  · rw [← algorithm_iff,solve]
    cases algorithm p <;> simp
  · intro w hw
    cases y : algorithm p with
    | false => simp [solve,y] at hw
    | true =>
      have z := Nat.find_spec (found p)
      simp only [Checks.ready,y,cond_true,accepts_iff] at z
      simp only [solve,y,cond_true,Option.some.injEq] at hw
      subst w
      exact z

end WilliamsSSE.Paper.Recognize
