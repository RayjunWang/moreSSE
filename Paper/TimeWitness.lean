import Paper.ImageWordCost
import Paper.BoundsOrbit
import Paper.CostOrbit
import Paper.PosLagBits

/-! # Reading entry bounds directly from the binary input size -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Witness
open Williams.PositiveDelay Matrix
open ShortLag (digits)
open Machine.Binary
variable {m n k l a b t r d : ℕ}

theorem width_of (u : k ≤ 2^b) : digits k ≤ b+1 := by
  apply digit_bound _ (Nat.succ_pos _)
  rw [pow_succ]
  have : 0 < (2:ℕ)^b := by positivity
  omega

theorem order_of {A : WilliamsSSE.Square} (e : ShortLag.size A ≤ r) : A.1 ≤ r := by
  have b := (ShortLag.order A).trans e
  rwa [Fintype.card_fin] at b

theorem square_of {A : WilliamsSSE.Square} (e : ShortLag.size A ≤ r) :
    Pivot.Small r (ints A.2) := by
  intro i j
  simpa using ShortLag.input e i j

theorem orbit_input (x : OrbitInput) (e : orbitSize x ≤ r) :
    Orbit.Input x.1.2 x.2 r r := by
  unfold orbitSize at e
  refine ⟨ShortLag.input (by omega),?_⟩
  intro i
  have u : digits (x.2 i).natAbs ≤ vectorSize x.2 :=
    Finset.single_le_sum (f:=fun i => digits (x.2 i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact (fits _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem sizes (x : Triple) (e : tripleSize x ≤ r) :
    x.1.1 ≤ r ∧ x.2.1.1 ≤ r ∧
    Pivot.Small r (ints x.1.2) ∧ Pivot.Small r (ints x.2.1.2) ∧
    Pivot.Small r x.2.2 := by
  unfold tripleSize at e
  have c : ShortLag.size x.1 ≤ r := by omega
  have d : ShortLag.size x.2.1 ≤ r := by omega
  exact ⟨order_of c,order_of d,square_of c,square_of d,
    (ImageBasis.input_small x.2.2).weaken (by omega)⟩

end WilliamsSSE.Paper.Fast.Witness
end
