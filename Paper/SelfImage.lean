import Paper.SelfSpace

/-! # The action modulo time and its separating profile -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SelfAction
open Williams Williams.PositiveDelay Williams.Components Matrix _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Linear (Lifts natural_iff postpone concat)
variable {m n p k l j q i N b d K : ℕ} {A : Mat m m} {B : Mat n n}
  {U V W Y : Mat m m} {X Z : Matrix (Fin m) (Fin m) ℤ} {E : Type}
open WilliamsSSE.Linear (endos Frame Pair tick dual forward)
variable {P : Type} [PartialOrder P] {r s : Fin m → P}

def image (A : Mat m m) (r : Fin m → P) (q : ℕ) :
    endos A r q →* (Equiv.Perm (Space A r q))ᵐᵒᵖ where
  toFun x :=
    let ht := (dual x).choose_spec.choose_spec
    MulOpposite.op ⟨step x,step (dual x).choose, undo ht, undo ht.rev⟩
  map_one' := by
    apply MulOpposite.unop_injective
    exact Equiv.ext (step_delay 1 0 (pow_zero _).symm)
  map_mul' x y := by
    apply MulOpposite.unop_injective
    exact Equiv.ext (step_mul x y)

theorem image_delay (a : Frame A r q) :
    image A r q (tick a) = 1 := by
  apply MulOpposite.unop_injective
  exact Equiv.ext (step_delay (tick a) q rfl)


open WilliamsSSE.Linear (adjust code)
variable [Fintype P]

theorem distinguish (c : Classifier A E) (a : Frame A r q) (hq : 0 < q) :
    ∃ f : Space A r q → (Fin m → Bool) × (E → E), Function.Injective f := by
  classical
  choose U k V h p using Linear.clear a hq
  choose d e using p
  let rep := Function.surjInv (onto A r q)
  have er : ∀ w, state (rep w) = w := Function.surjInv_eq (onto A r q)
  refine ⟨fun w => (code a (rep w),c.permutation (h (rep w))),?_⟩
  intro x y eq
  have same : adjust a (rep x) = adjust a (rep y) := Linear.fixed a (congrArg Prod.fst eq)
  have ag : c.permutation (h (rep x)) = c.permutation (h (rep y)) :=
    Equiv.ext (congrFun (congrArg Prod.snd eq))
  have v := (views_iff c (h (rep x)) (h (rep y))).mpr ag
  rw [e,e,shift,shift,same] at v
  obtain ⟨t,j,b⟩ := dual (adjust a (rep y))
  have u : step (adjust a (rep y)) (state (rep x)) =
      step (adjust a (rep y)) (state (rep y)) := by
    rw [act,act]
    exact Subtype.ext v
  exact (er x).symm.trans (((undo b).injective u).trans (er y))

end WilliamsSSE.Paper.SelfAction
end
