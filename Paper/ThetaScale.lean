import Paper.ThetaPower

/-! # Substitution commutes with the cyclic self-character -/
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

theorem scale_value (hn : 0 < N) (c : ℕ) (p : f.coeff 0=1) (e : u*v=1+a*f) :
    theta N ((value_at_zero c f).trans p) (substY c u)=
      action hn c (theta N p u) := by
  let h := Nat.lt_succ_self N
  obtain ⟨U,t⟩ := (stableL u v) ids
  obtain ⟨V,w⟩ := (unitPair p e).right ids
  change Displays ids V (J f u a v) at w
  obtain ⟨r,b⟩ := inverse_at ((N+1)+(N+1)) p
  apply (encode_bijective hn).1
  apply Subtype.ext
  rw [action_spec,encode_theta hn h _ (changed_pair c e)
    (unitLift ((value_at_zero c f).trans p) (changed_pair c e) (changed_balance c b)
      _ _ (new_L c t) (new_J c p e w)),
    encode_theta hn h p e (unitLift p e b U V t w),
    change_word c _ p e b t w,← MonoidHom.comp_apply,push_comp,down_scale,← push_comp,MonoidHom.comp_apply]

theorem scale_range (hn : 0 < N) (p : f.coeff 0=1) (h : f=1+(c:Z)*g)
    (e : Invertible (substY c f) u) :
    ∃ z, theta N ((value_at_zero c f).trans p) u=action hn c z := by
  obtain ⟨b,y,a,t,w⟩ := pull h e.bijective
  refine ⟨theta N p b,?_⟩
  rw [← scale_value hn c p t,theta,w]
  rfl


end WilliamsSSE.Paper.Theta
end
