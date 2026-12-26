import SSE

/-! # Orbit maps relative to chosen representatives -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Orbits Orders Equiv Finset
variable {X : Type} [LinearOrder X] {d : ℕ} [NeZero d] {W : Wheel d X}
  {G : Type} [AddCommGroup G]

omit [LinearOrder X] in
theorem iso_ext {f g : Iso W W} (p : ∀ x, f.e x = g.e x) : f = g := by
  have h : f.e = g.e := Equiv.ext p
  cases f; cases g
  dsimp only at h
  cases h
  rfl

theorem shift_to {x y : X} (e : W.origin x = W.origin y) :
    W.move x (W.phase y - W.phase x) = y := by
  calc
    _ = W.move (W.move (W.origin x).val (W.phase x)) (W.phase y - W.phase x) := by
      rw [W.decode]
    _ = y := by rw [W.add,add_sub_cancel,e,W.decode]

theorem on_reps (r : W.Base → X) (h : ∀ t, W.origin (r t) = t)
    {f g : Iso W W} (a : ∀ t, f.e (r t) = g.e (r t)) : f = g := by
  apply iso_ext
  intro x
  have q := shift_to (h (W.origin x))
  rw [← q,f.comm,g.comm,a]

def framed (r : W.Base → X) (π : Perm W.Base) (s : W.Base → Fin d) : Iso W W :=
  Iso.arrange π fun t => s t + (W.phase (r (π t)) - W.phase (r t))

theorem framed_perm (r : W.Base → X) (π : Perm W.Base) (s : W.Base → Fin d) :
    (framed r π s).perm = π := Iso.origin_arrange _ _

theorem framed_eval (r : W.Base → X) (h : ∀ t, W.origin (r t) = t)
    (π : Perm W.Base) (s : W.Base → Fin d) (t : W.Base) :
    (framed r π s).e (r t) = W.move (r (π t)) (s t) := by
  change W.move (π (W.origin (r t))).val ((s (W.origin (r t)) +
    (W.phase (r (π (W.origin (r t)))) - W.phase (r (W.origin (r t))))) + W.phase (r t)) = _
  rw [h,add_assoc,sub_add_cancel,add_comm]
  have b := W.decode (r (π t))
  rw [h] at b
  rw [← W.add,b]

theorem framed_cost [Fintype X] (r : W.Base → X) (π : Perm W.Base) (s : W.Base → Fin d)
    (p : Fin d →+ G) (z : G) :
    (framed r π s).cost p z = p (∑ t, s t) + Orbits.sign z π := by
  rw [framed,Iso.cost_arrange,sum_add_distrib,sum_sub_distrib,
    Equiv.sum_comp π (fun t => W.phase (r t)),sub_self,add_zero]

theorem framed_all (r : W.Base → X) (h : ∀ t, W.origin (r t) = t)
    (f : Iso W W) : ∃ π s, f = framed r π s := by
  refine ⟨f.perm,fun t => W.phase (f.e (r t)) - W.phase (r (f.perm t)),on_reps r h ?_⟩
  intro t
  rw [framed_eval _ h]
  symm
  apply shift_to
  rw [h,← f.origin_comm (r t),h]
  rfl

end WilliamsSSE.Paper.Decoration
end
