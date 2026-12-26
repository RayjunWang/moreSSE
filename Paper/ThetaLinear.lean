import Paper.ThetaScale

/-! # The linear factor in the two small cyclic presentations -/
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

def factor (n : ℕ) : Z := 1-(n:Z)*X

theorem first (c : ℕ) : (factor c).coeff 0=1 := by simp [factor]

theorem scaled (c : ℕ) : factor (c*c) = substY c (factor c) := by
  rw [factor,Nat.cast_mul,factor,map_sub,map_one,map_mul,map_natCast,subst_X,y]
  ring

theorem linear_range (hn : 0 < N) (s : Invertible (factor (c*c)) u) :
    ∃ v, theta N (first (c*c)) u=action hn c v := by
  have h : factor c=1+(c:Z)*(-X) := by rw [factor,mul_neg,sub_eq_add_neg]
  rw [scaled] at s
  rw [congr (scaled c) _ ((value_at_zero c (factor c)).trans (first c))]
  exact scale_range hn (first c) h s

theorem double_zero (x : SG.Vector 2) : 2 • x=0 := by
  funext i
  fin_cases i
  · exact (show ∀ z : Fin 1, (2:ℕ) • z=0 by decide) (x 0)
  · exact (show ∀ z : Fin 2, (2:ℕ) • z=0 by decide) (x 1)

theorem linear_two (s : Invertible (factor 4) u) : theta 2 (first 4) u=0 := by
  obtain ⟨v,t⟩ := linear_range (c:=2) (by decide : 0 < 2) s
  rw [t]
  exact all_zero _ (show Multiple 2 2 from by
    intro a h b
    interval_cases a <;> decide) v

theorem linear_three (s : Invertible (factor 9) u) :
    theta 3 (first 9) u ∈ away 3 _ := by
  obtain ⟨v,t⟩ := linear_range (c:=3) (by decide : 0 < 3) s
  rw [t]
  exact odd (by decide : Nat.Prime 3) (by decide) (dvd_refl 3) _


end WilliamsSSE.Paper.Theta
end
