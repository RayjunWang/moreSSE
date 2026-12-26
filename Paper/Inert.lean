import Paper.Arrow
import Paper.OnePeriod

/-! # Transport of the finite inert realization property -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix
open Williams.PositiveDelay Bridge Action
open Periods Orbits
variable {I J M : Type} {m n N : ℕ} [AddCommGroup M] [Module Z M]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ}
  {g : I → M} {f : J → M}
  {α : Fin m ≃ I} {β : Fin n ≃ J} {u : Moves (number A α) (number B β)}

def Inert [Fintype I] (N : ℕ) (A : Matrix I I ℕ) (g : I → M) (α : Fin m ≃ I) : Prop :=
  ∀ p : Self N (number A α), (SG.plan N).value p = 0 →
    ∃ u, Arrow A A g g α α u ∧ inspect N u = p

theorem inverse_at (N : ℕ) (u : Moves (number A α) (number B β)) (i : Fin N) :
    inspect N (inverse u) i = (inspect N u i).symm := by
  have t : (inspect N (inverse u) i).e = ((inspect N u i).symm).e := Equiv.ext (fun _ => rfl)
  have ex : ∀ (f g : Iso (W (number B β) i) (W (number A α) i)), f.e = g.e → f = g := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ e
    dsimp only at e
    cases e
    rfl
  exact ex _ _ t

theorem transported_cost {X : Type} [AddCommGroup X] (F : Plan X)
    {C : Signed.Mat m m} {D : Signed.Mat n n}
    (v : Plan.Match F.limit C D) (w : Plan.Match F.limit C C)
    (z : F.value w = 0) :
    F.value (fun i => ((v i).symm.comp (w i)).comp (v i)) = 0 := by
  rw [F.value_comp (fun i => (v i).symm.comp (w i)) v,
    F.value_comp (fun i => (v i).symm) w,F.value_inverse,z,add_zero,neg_add_cancel]

theorem pull [Fintype I] [Fintype J] [DecidableEq I] (p : Arrow A B g f α β u)
    (a : Model (turn (ints A)) g) (t : Inert N B f β) : Inert N A g α := by
  intro w z
  let v : Self N (number B β) := fun i =>
    ((inspect N u i).symm.comp (w i)).comp (inspect N u i)
  have y : (SG.plan N).value v = 0 :=
    transported_cost (SG.plan N) (inspect N u) w z
  obtain ⟨b,q,c⟩ := t _ y
  refine ⟨_,(p.join q).join (p.symm a),?_⟩
  funext i
  rw [inspect_comp,inspect_comp,c,inverse_at]
  apply iso_ext
  intro x
  simp only [v,Iso.comp,Iso.symm,Equiv.trans_apply,Equiv.symm_apply_apply]

end WilliamsSSE.Paper.Decoration
end
