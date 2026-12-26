import Paper.PositiveMaps

/-!
# The map from the stationary direct limit to the polynomial cokernel
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix Polynomial
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Bridge
variable {m n k a : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n}

abbrev Presentation (A : Mat m m) := Coker (turn (ints A))

theorem columnModel (A : Mat m m) : Model (turn (ints A)) (initial A) :=
  canonical _

def sendColumn (A : Mat m m) (i : ℕ) : Column m →ₗ[ℤ] Presentation A where
  toFun v := (X : ℤ[X])^i • evInt (initial A) v
  map_add' u v := by rw [map_add,smul_add]
  map_smul' j v := by
    rw [map_smul]
    exact smul_comm _ _ _

theorem send_raise (A : Mat m m) (i j : ℕ) (h : i ≤ j) (x : Column m) :
    sendColumn A j (bond A i j h x) = sendColumn A i x := by
  change (X : ℤ[X])^j • evInt (initial A) (ints (A^(j-i)) *ᵥ x) = _
  rw [ints_pow,show j = i+(j-i) from (Nat.add_sub_of_le h).symm]
  rw [Nat.add_sub_cancel_left,pow_add,mul_smul,(columnModel A).travel]
  rfl

def ontoPresentation (A : Mat m m) : D A →ₗ[ℤ] Presentation A :=
  Module.DirectLimit.lift ℤ ℕ _ (bond A) (sendColumn A) (send_raise A)

theorem onto_level (A : Mat m m) (i : ℕ) (x : Column m) :
    ontoPresentation A (atLevel A i x) = (X : ℤ[X])^i • evInt (initial A) x :=
  Module.DirectLimit.lift_of _ _ _

end WilliamsSSE.Paper.Stationary
end
