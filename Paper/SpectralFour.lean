import Paper.SpectralPrime

/-! # The square root of time on the full four-shift -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Spectral
open Williams WilliamsSSE.Bridge Polynomial Matrix Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Restriction.Truncation
open Williams.Layer Layers _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar
open Williams.PositiveDelay WilliamsSSE.Periods WilliamsSSE.Orbits
open WilliamsSSE.Signed (Mat)
open Decoration
open scoped Fin.CommRing Fin.NatCast
variable {p n m N i : ℕ}

theorem two_two : scalar 4 = scalar 2 * scalar 2 := by
  ext i j
  simp [Matrix.mul_apply, scalar]

def halfTime : Stationary.Rep (scalar 4) (scalar 4) :=
  ⟨scalar 2,scalar 2,1,0,by constructor <;> ext <;> norm_num [Matrix.mul_apply,scalar]⟩

theorem four_step (N : ℕ) :
    Signed.Chain (SG.rule N) (ints (scalar 4)) (ints (scalar 4)) (ints (scalar 2))
      ((SG.rule N).cost (ints (scalar 2)) (ints (scalar 2))) := by
  apply Signed.Chain.step <;> rw [← ints_mul,← two_two]

theorem step_value (hn : 0 < N) :
    (SG.rule N).cost (ints (scalar 2)) (ints (scalar 2)) =
      Dilation.action hn 2 (Stationary.timeValue (scalar 2) N) := by
  let B := ints (scalar 2)
  let A := ((2:ℕ):ℤ) • B
  have q : A = ints (scalar 4) := by
    ext i j
    change ((2:ℕ):ℤ) * ((2:ℕ):ℤ) = ((4:ℕ):ℤ)
    norm_num
  have r : Charge (SG.rule N) A A (generators (turn A))
      (Marks.cols (generators (turn A)) (cm B)) ((SG.rule N).cost B B) := by
    refine ⟨0,B,?_,by rw [pow_zero,one_smul]⟩
    rw [zero_smul,add_zero,q]
    exact four_step N
  have t : (1:Matrix (Fin 1) (Fin 1) ℤ)*B=B^1 := by simp
  rw [← r.price_eq (canonical _),dilation hn 2 rfl t (canonical _) (canonical _),
    time (canonical _),Stationary.timeValue,Signed.Node.ints_one]
  rfl

end WilliamsSSE.Paper.Spectral
end
