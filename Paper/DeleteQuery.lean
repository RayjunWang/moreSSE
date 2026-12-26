import Paper.DeleteSizes

/-! # Dependence only on primitive calls within the displayed bounds -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}
variable {a b c d r s : ℕ} {t : I}

def Agree (d a r : ℕ) (f z : Test) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {X : Matrix I J ℤ},
    Size d a r A B X → f A B X = z A B X

def phaseHeight (d a r : ℕ) := earlyHeight d (powerHeight d a) (earlyHeight d a r)
def queryHeight (d a : ℕ) := powerHeight d (height d a)
def queryWidth (d a r : ℕ) := phaseHeight d (height d a) (total d a r d)

variable {f z : Test}

theorem Agree.one (e : Agree d (powerHeight d a) (earlyHeight d (powerHeight d a) r) f z)
    (s : Size d a r A B X) (o : I) : Prescription.one f A B X o = Prescription.one z A B X o := by
  unfold Prescription.one
  dsimp only
  have y := s.budget
  exact e ((s.power ((period_cap A o).trans (by omega))).diagonal _ _ _)

theorem Agree.classes (e : Agree d (powerHeight d a) (phaseHeight d a r) f z)
    (s : Size d a r A B X) : Prescription.classes f A B X = Prescription.classes z A B X := by
  unfold Prescription.classes
  dsimp only
  apply congrArg allTrue
  funext x
  split
  · exact Agree.one (a:=a) (r:=earlyHeight d a r) e (s.diagonal _ _ _) _
  · rfl

end WilliamsSSE.Paper.Prescription
