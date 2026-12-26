import Paper.OrbitFrame

/-! # Single-orbit generators of a permutation with phases -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Orbits Orders Equiv Finset
variable {X : Type} [LinearOrder X] [Fintype X] {d : ℕ} [NeZero d] {W : Wheel d X}
  {G : Type} [AddCommGroup G]

theorem swap_ordered (p : G) (hp : p+p = 0)
    {x y : W.Base} (h : x < y) : Orbits.sign p (Equiv.swap x y) = p := by
  have he : Function.Involutive (Equiv.swap x y) := Equiv.swap_apply_self _ _
  have num : swaps (Equiv.swap x y) = 1 := by
    rw [swaps,sum_eq_single x]
    · simp [h]
    · intro i _ n
      by_cases a : i = y
      · subst i
        simp [mark,h.not_gt]
      · simp [Equiv.swap_apply_of_ne_of_ne n a,mark]
    · simp
  rw [sign_swaps p hp _ he,num,one_smul]

theorem swap_price (p : G) (hp : p+p = 0)
    {x y : W.Base} (h : x ≠ y) : Orbits.sign p (Equiv.swap x y) = p := by
  rcases lt_or_gt_of_ne h with a | a
  · exact swap_ordered p hp a
  rw [swap_comm]
  exact swap_ordered p hp a

theorem generates (r : W.Base → X) (h : ∀ t, W.origin (r t) = t)
    (P : Iso W W → Prop) (unit : P (Iso.id W)) (join : ∀ f g, P f → P g → P (f.comp g))
    (flip : ∀ x y, x ≠ y → P (framed r (swap x y) 0))
    (step : ∀ t (i : Fin d), P (framed r 1 (fun z => if z = t then i else 0)))
    (f : Iso W W) : P f := by
  have first : P (framed r 1 0) := by
    have a : framed r 1 0 = Iso.id W := by
      apply on_reps r h
      intro t
      rw [framed_eval _ h,Pi.zero_apply,W.start]
      rfl
    rwa [a]
  obtain ⟨π,s,rfl⟩ := framed_all r h f
  have hor : P (framed r π 0) := by
    induction π using Perm.swap_induction_on with
    | one => exact first
    | swap_mul π x y hn ih =>
      have a : framed r (swap x y * π) 0 = (framed r π 0).comp (framed r (swap x y) 0) := by
        apply on_reps r h
        intro t
        simp only [Iso.comp,trans_apply,framed_eval _ h,Pi.zero_apply,W.start,Perm.mul_apply]
      rw [a]
      exact join _ _ ih (flip x y hn)
  have vert (u : Finset W.Base) : P (framed r 1 (fun t => if t ∈ u then s t else 0)) := by
    induction u using Finset.induction_on with
    | empty => simp only [notMem_empty,if_false]; exact first
    | @insert x u hx ih =>
      let g := framed r 1 (fun t => if t = x then s x else 0)
      let k := framed r 1 (fun t => if t ∈ u then s t else 0)
      have a : framed r 1 (fun t => if t ∈ insert x u then s t else 0) = k.comp g := by
        apply on_reps r h
        intro t
        simp only [g,k,Iso.comp,trans_apply,framed_eval _ h,Perm.one_apply,
          Iso.comm,W.add,mem_insert]
        by_cases b : t = x
        · subst t; simp [hx]
        simp [b]
      rw [a]
      exact join _ _ ih (step x (s x))
  have v : P (framed r 1 s) := by simpa only [mem_univ,if_true] using vert univ
  have a : framed r π s = (framed r 1 s).comp (framed r π 0) := by
    apply on_reps r h
    intro t
    simp only [Iso.comp,trans_apply,framed_eval _ h,Perm.one_apply,
      Iso.comm,Pi.zero_apply,W.start]
  rw [a]
  exact join _ _ v hor

end WilliamsSSE.Paper.Decoration
end
