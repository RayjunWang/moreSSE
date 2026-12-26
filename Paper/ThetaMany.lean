import Paper.ThetaPower

/-! # Additivity for arbitrary indexed products of cyclic presentations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Theta
open Williams WilliamsSSE.Bridge Polynomial Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
open Williams.Layer Williams.PositiveDelay
open Renewal _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar Layers
variable {k c m N : ℕ} {f u v a g : Z}

variable {ι : Type*} {F : ι → Z}

theorem based_prod (p : ∀ i, (F i).coeff 0=1) (s : Finset ι) :
    (∏ i ∈ s, F i).coeff 0=1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h]
    exact based_mul (p i) ih

theorem product_sum (hn : 0 < N) (p : ∀ i, (F i).coeff 0=1) (s : Finset ι)
    (e : Invertible (∏ i ∈ s, F i) u) :
    theta N (based_prod p s) u = ∑ i ∈ s, theta N (p i) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have t : (1:Z).coeff 0 = 1 := by simp
    have b : Invertible ((1:Z)^0) u := by simpa using e
    rw [congr (show (∏ i ∈ (∅:Finset ι), F i)=(1:Z)^0 by simp) _ (based_pow t _),
      power hn t b,zero_smul,Finset.sum_empty]
  | @insert i s h ih =>
    rw [Finset.prod_insert h] at e
    rw [congr (Finset.prod_insert h) _ (based_mul (p i) (based_prod p s)),
      add hn (p i) (based_prod p s) e,ih e.factors.2,Finset.sum_insert h]

end WilliamsSSE.Paper.Theta
end
