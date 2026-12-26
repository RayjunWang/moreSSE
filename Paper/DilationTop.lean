import Paper.DilationEven

/-! # The diagonal coefficient of the substitution -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
variable {q p r i : ℕ} [NeZero q]
variable {G : Type} [AddCommGroup G] {hn : 0 < N}

theorem lonely {X : Type} [LinearOrder X] [Fintype X] (e : X ≃ X) :
    Orbits.sign (0:G) e = 0 := by simp [Orbits.sign,Orbits.inv]

theorem absent (c N : ℕ) (z : ¬m ∣ d) : SG.level N (motion c m) d = 0 := by
  let _ := empty c z
  have h : (move c m d).index = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    exact isEmptyElim (show Reps c m d from x)
  have u : Orbits.sign (SG.sign N d) (move c m d).perm = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    exact isEmptyElim (show Reps c m d from x)
  change SG.rotation N d (move c m d).index + Orbits.sign (SG.sign N d) (move c m d).perm = 0
  rw [h,map_zero,u,zero_add]

theorem vanish_sign (t : N < d+d) : SG.sign N d = 0 := by
  rw [SG.link,SG.outside _ _ t,SG.beyond _ _ t,AddMonoidHom.zero_apply,add_zero]

theorem self_index (m c : ℕ) [NeZero m] : (move c m m).index = (↑(c^m) : Fin m) := by
  have e := phase_index (dvd_refl m) (dvd_refl m) c
  rw [first_count] at e
  exact (Fin.cast_val_eq_self _).symm.trans e

theorem top (hm : 0 < m) (r : 1 < m) (c : ℕ) :
    action hm c (generator m m) = (c^m) • generator m m := by
  rw [on_generator hm c r,SG.price_eq]
  let i : Fin m := ⟨m-1,by omega⟩
  rw [Finset.sum_eq_single i]
  · have h : i.val+1=m := Nat.sub_add_cancel hm
    have a : ∀ (d : ℕ) [NeZero d], d=m →
        SG.level m (motion c m) d = (c^m) • generator m m := by
      intro d _ e
      subst d
      change SG.rotation m m (move c m m).index + Orbits.sign (SG.sign m m) (move c m m).perm = _
      rw [vanish_sign (by omega),lonely,add_zero,self_index,
        generator,← map_nsmul,nsmul_one]
    exact a _ h
  · intro j _ e
    apply absent
    intro h
    have b := Nat.le_of_dvd (Nat.succ_pos _) h
    exact e (Fin.ext (by dsimp [i];omega))
  simp

omit [NeZero m] in
theorem lower (b : 1 < m) (t : m ≤ N) (h : PrimaryZero hn p c) (k : ℕ)
    [NeZero k] (r : 1 < k) :
    action (show 0 < m by omega) c (generator m k) ∈ away p _ := by
  have a := away_map (SG.project t) (h (generator N k))
  rw [on_generator _ c r,SG.project_price] at a
  rw [on_generator _ c r]
  exact a

end WilliamsSSE.Paper.Dilation
end
