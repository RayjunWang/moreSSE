import Paper.DilationPair

/-! # Naturality of the lifted comparison word -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation.Scalar
open Williams WilliamsSSE.Bridge Polynomial Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
open Williams.Layer Williams.PositiveDelay
open Renewal
variable {k c m N : ℕ} {f u v a g : Z}

variable {r : RingAt k} {U V : St Z}

theorem new_L (c : ℕ) (h : Displays ids U (L u v)) :
    Displays ids (push (substY c) U) (L (substY c u) (substY c v)) := by
  rw [changed_L]
  apply display_map _ h
  rw [← changed_L]
  exact stableL _ _

theorem new_J (c : ℕ) (q : f.coeff 0 = 1) (e : u*v=1+a*f)
    (t : Displays ids V (J f u a v)) :
    Displays ids (push (substY c) V)
      (J (substY c f) (substY c u) (substY c a) (substY c v)) := by
  rw [changed_J]
  apply display_map _ t
  rw [← changed_J]
  exact (unitPair ((value_at_zero c f).trans q) (changed_pair c e)).right

theorem change_normal (c : ℕ) (f : Z) (r : RingAt k) :
    balance (reduce k (substY c f)) (scale c k r) =
      push (scale c k) (balance (reduce k f) r) := by
  simp [balance,swap,push_root,scale_reduce]

theorem change_word (c : ℕ) (hk : 0 < k) (q : f.coeff 0 = 1) (e : u*v=1+a*f)
    (w : reduce k f * r = 1) (h : Displays ids U (L u v)) (t : Displays ids V (J f u a v)) :
    (unitLift ((value_at_zero c f).trans q) (changed_pair c e) (changed_balance c w) _ _
      (new_L c h) (new_J c q e t)).relative hk =
      push (scale c k) ((unitLift q e w U V h t).relative hk) := by
  rw [Lifts.relative,Lifts.relative,strip_map _ _ _ (aug_scale c hk)]
  congr 1
  change Character.comparison (reduce k) (balance (reduce k (substY c f)) (scale c k r))
    (balance (reduce k (substY c f)) (scale c k r)) (push (substY c) U) (push (substY c) V) =
    push (scale c k) (Character.comparison (reduce k) (balance (reduce k f) r)
      (balance (reduce k f) r) U V)
  rw [change_normal]
  simp only [Character.comparison,commutes,map_mul,map_inv]

theorem down_relative (h : N ≤ k) (hn : 0 < N) (hk : 0 < k) {z : St (RingAt k)}
    (a : Relative (aug hk) z) :
    Relative (aug hn) (push (downgrade h) z) :=
  ⟨kernel_any _ a.1,by rw [← MonoidHom.comp_apply,push_comp,aug_downgrade _ _ hk,a.2]⟩

theorem down_change (h : N ≤ k) (hn : 0 < N) (hk : 0 < k) (b : Multiple N c)
    {z : St (RingAt k)} (a : Relative (aug hk) z) :
    push (downgrade h) (push (scale c k) z) = 1 := by
  rw [← MonoidHom.comp_apply,push_comp,down_scale,← push_comp,MonoidHom.comp_apply]
  exact kills hn b (down_relative h hn hk a)

end WilliamsSSE.Paper.Dilation.Scalar
end
