import Paper.RenewalScalar

/-! # The scalar relation of a renewal graph -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}
open Williams.PositiveDelay Matrix

variable {M : Type} [AddCommGroup M] [Module Z M]

abbrev pencil (m : ℕ) (p : ℕ → ℕ) := turn (ints (graph m p))

theorem advance (g : Fin (m+1) → M) (p : ℕ → ℕ) (i : Fin m) :
    Marks.cols g (cm (ints (graph m p))) i.succ = g i.castSucc := by
  unfold Marks.cols Marks.ev
  rw [Finset.sum_eq_single_of_mem i.castSucc (mem_univ _)]
  · simp [cm,ints_apply,rise (p:=p) (i:=i.castSucc) (j:=i.succ) rfl]
  intro j _ e
  have v : i.val ≠ j.val := by intro q; exact e (Fin.ext q.symm)
  simp [cm,ints_apply,graph,v]

theorem base_relation {g : Fin (m+1) → M} (w : ∀ i, (X:Z)^i.val • g 0 = g i) :
    (X:Z) • Marks.cols g (cm (ints (graph m p))) 0 = seriesOf p m • g 0 := by
  rw [seriesOf,Finset.sum_smul,Marks.cols,Marks.ev,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [← w i,pow_succ',mul_smul,mul_smul,smul_comm (X:Z)]
  simp [cm,ints_apply]

theorem forced {g : Fin (m+1) → M} (w : Marks.cols g (pencil m p) = 0) :
    ∀ i : Fin (m+1), (X:Z)^i.val • g 0 = g i := by
  have v := turn_iff.mp w
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have y := congrFun v i.succ
    rw [Pi.smul_apply,advance] at y
    rw [Fin.val_succ,pow_succ',mul_smul,← Fin.val_castSucc i,ih,y]

theorem relation {g : Fin (m+1) → M} :
    Marks.cols g (pencil m p) = 0 ↔
      (1-seriesOf p m) • g 0 = 0 ∧ ∀ i : Fin (m+1), (X:Z)^i.val • g 0 = g i := by
  rw [sub_smul,one_smul,sub_eq_zero]
  constructor
  · intro w
    refine ⟨?_,forced w⟩
    have y := congrFun (turn_iff.mp w) 0
    rw [Pi.smul_apply,base_relation (forced w)] at y
    exact y.symm
  rintro ⟨v,u⟩
  apply turn_iff.mpr
  funext i
  rw [Pi.smul_apply]
  cases i using Fin.cases with
  | zero => rw [base_relation u]; exact v.symm
  | succ i =>
    rw [advance,← u i.castSucc,← mul_smul,← pow_succ']
    exact u i.succ

def poles (m : ℕ) (i : Fin (m+1)) : Z := X^i.val
def names (m : ℕ) (f : Z) := red f ∘ poles m

theorem realization (e : f = 1-seriesOf p m) : Model (pencil m p) (names m f) := by
  subst f
  have w := relation.mp (canonical (pencil m p)).kills
  apply cyclic (poles m) 0 (by simp [poles]) _ w.1 w.2
  apply relation.mpr
  refine ⟨annihilates _ _,fun i => ?_⟩
  simp [poles,reduce_smul]

end WilliamsSSE.Paper.Renewal
end
