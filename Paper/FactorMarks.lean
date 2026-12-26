import Paper.FactorIndex

/-! # The three-copy presentation and its canonical markings -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]

def flat (N : ℕ) : M3 := Matrix.of fun _ _ => seed N
def startPoly (N : ℕ) : M3 := 1-flat N
def startNames (N : ℕ) : Slot → Renewal.Space (basePoly N) :=
  Renewal.red (basePoly N) ∘ (fun _ => 1)

theorem flat_cols (g : Slot → M) (i : Slot) :
    Marks.cols g (startPoly N) i = g i - ∑ j, seed N • g j := by
  rw [startPoly,Delay.cols_sub,cols_id]
  rfl

theorem flat_uniform (v : M) (i : Slot) :
    Marks.cols (fun _ => v) (startPoly N) i = basePoly N • v := by
  rw [flat_cols,identity,sub_smul,one_smul,mul_smul,Finset.sum_const]
  simp [Slot]
  rw [show (3:Z) = ((3:ℕ):Z) by norm_num,Nat.cast_smul_eq_nsmul]

theorem conditions (g : Slot → M) (h : Marks.cols g (startPoly N) = 0) (i : Slot) :
    basePoly N • g i = 0 ∧ ∀ j, (1:Z) • g i = g j := by
  have e (i : Slot) : g i = ∑ j, seed N • g j := sub_eq_zero.mp
    ((flat_cols g i).symm.trans (congrFun h i))
  have t : (fun _ : Slot => g i) = g := funext fun j => (e i).trans (e j).symm
  exact ⟨by rw [← flat_uniform (g i) i,t,h];rfl,fun j => by rw [one_smul];exact congrFun t j⟩

theorem start_model (N : ℕ) : Model (startPoly N) (startNames N) := by
  let i : Slot := .inl 0
  have t := conditions _ (canonical (startPoly N)).kills i
  apply Renewal.cyclic (fun _ => 1) i rfl _ t.1 t.2
  funext j
  change Marks.cols (fun _ => Renewal.red (basePoly N) 1) (startPoly N) j = 0
  rw [flat_uniform,Renewal.annihilates]

def diagram : M3 := triple a - flat N
def named := Marks.cols (startNames N) (triple a).adjugate

theorem relation : triple a * startPoly N = diagram a := by
  have s : triple a * flat N = flat N := by
    ext i j
    simp only [flat,Matrix.mul_apply,Matrix.of_apply,← Finset.sum_mul,fixes,one_mul]
  rw [startPoly,Matrix.mul_sub,Matrix.mul_one,s]
  rfl

theorem record : Model (diagram a) (named a) ∧
    Marks.cols (named a) (triple a) = startNames N :=
  Saturation.model_after (start_model N) (triple_lift a).det (det_one (n:=Slot) (R:=Z))
    ((relation a).trans (Matrix.mul_one _).symm)

end WilliamsSSE.Paper.Factorial
end
