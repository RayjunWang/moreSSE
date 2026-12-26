import Paper.DilationDisplays

/-! # Explicit lifts for any unit on a cyclic module -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation.Scalar
open Williams WilliamsSSE.Bridge Polynomial Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
open Williams.Layer Williams.PositiveDelay
open Renewal
variable {k c m N : ℕ} {f u v a g : Z}

def unitPair (q : f.coeff 0 = 1) (e : u*v=1+a*f) :
    Bridge.Pair (diag f) (diag f) (times (Renewal.red f u) ∘ marks f) (marks f) where
  L := L u v
  D := J f u a v
  eqn := J_eq e
  det := detL _ _
  det' := J_det e
  act := identifies e
  left := stableL _ _
  right := Elementary.both (stableL _ _) (detL _ _) (J_det e)
    (Renewal.based q) (Renewal.based q) (J_eq e)

def unitLift {r : RingAt k} (q : f.coeff 0 = 1) (e : u*v=1+a*f)
    (w : reduce k f * r = 1) (U V : St Z)
    (h : Displays ids U (L u v)) (t : Displays ids V (J f u a v)) :
    Lifts ids k (diag f) (diag f) (times (Renewal.red f u) ∘ marks f) (marks f) where
  toPair := unitPair q e
  u := U
  v := V
  left_lift := h
  right_lift := t
  W := balance (reduce k f) r
  src := balances w
  dst := balances w

theorem value_at_zero (c : ℕ) (f : Z) :
    (substY c f).coeff 0 = f.coeff 0 := by
  have h : Elementary.aug.comp (substY c) = Elementary.aug := by
    apply Polynomial.ringHom_ext
    · intro i
      rw [show Polynomial.C i = (i:Z) by simp,map_intCast,map_intCast]
    rw [RingHom.comp_apply,subst_X,y]
    simp [Elementary.aug]
  exact DFunLike.congr_fun h f

theorem changed_pair (c : ℕ) (e : u*v=1+a*f) :
    substY c u * substY c v = 1 + substY c a * substY c f := by
  rw [← map_mul,e,map_add,map_one,map_mul]

theorem changed_balance {r : RingAt k} (c : ℕ) (w : reduce k f * r = 1) :
    reduce k (substY c f) * scale c k r = 1 := by
  rw [← scale_reduce,← map_mul,w,map_one]

theorem changed_L (c : ℕ) (u v : Z) :
    L (substY c u) (substY c v) = (substY c).mapMatrix (L u v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L]

theorem changed_J (c : ℕ) (f u a v : Z) :
    J (substY c f) (substY c u) (substY c a) (substY c v) =
      (substY c).mapMatrix (J f u a v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

end WilliamsSSE.Paper.Dilation.Scalar
end
