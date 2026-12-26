import Paper.GyrationSelect
import Paper.GyrationParity

/-!
# Coordinate form of the sign-gyration sum
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SignGyration
open Finset WilliamsSSE.Orbits WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
variable {N d m n : ℕ}

variable {A : Mat m m} {B : Mat n n}

theorem turns (f : (i : Fin N) → Fin (i.val+1)) (j : Fin N) :
    (∑ i : Fin N, SG.rotation N (i.val+1) (f i) j) = f j := by
  rw [sum_eq_single j]
  · simp [SG.rotation,SG.transfer]
  · intro i _ ne
    have v : i.val+1 ≠ j.val+1 := by omega
    exact dif_neg v
  · simp

theorem contribution (w : Plan.Match N A B) (i : Fin N) :
    (w i).cost (SG.rotation N (i.val+1)) (SG.sign N (i.val+1)) =
      SG.rotation N (i.val+1) (w i).index + signAt w (i.val+1) • SG.sign N (i.val+1) := by
  rw [Iso.cost,signAt_succ,sign_parity _ (SG.twice N (i.val+1))]

/-- The rotation is measured in the group of order j.val + 1.
The second summand vanishes at every odd period. -/
theorem formula (w : Plan.Match N A B) (j : Fin N) :
    ((SG.plan N).value w) j =
      (w j).index + bitSum (signAt w) j • Orbits.half (j.val+1) := by
  change (∑ i : Fin N, (w i).cost (SG.rotation N (i.val+1)) (SG.sign N (i.val+1))) j = _
  simp_rw [contribution]
  rw [sum_add_distrib,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  simp only [Pi.smul_apply]
  exact congrArg₂ (· + ·) (turns (fun i => (w i).index) j) (total (signAt w) j)

theorem odd (w : Plan.Match N A B) (j : Fin N) (h : ¬ 2 ∣ j.val+1) :
    ((SG.plan N).value w) j = (w j).index := by
  rw [formula,odd_zero _ _ h,zero_smul,add_zero]

end WilliamsSSE.Paper.SignGyration
end
