import Paper.ComparisonProfile
import Paper.FormsBits

/-! # The number of possible continuation states -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparisons
open WilliamsSSE.Linear
open Williams Williams.PositiveDelay Williams.Components
variable {I J P : Type} [Fintype I] [Fintype J] [PartialOrder P] [DecidableEq P]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {r : I → P} {q : ℕ}

variable [LinearOrder I] [Fintype P]
theorem inject_profiles (lift : SG.FiniteMixing) (ra : Recurrent A)
    (a : Frame A r q) (hq : 0 < q) (B : Matrix J J ℕ) :
    ∃ f : Space A B r q → (I → Bool) × Paints (Fintype.card I) I I,
      Function.Injective f := by
  choose U k V h p using Linear.clear a hq
  choose d e using p
  obtain ⟨g,sep⟩ := recurrent lift le_rfl ra ra
  let rep := Function.surjInv (onto A B r q)
  have er : ∀ w, state B (rep w) = w := Function.surjInv_eq (onto A B r q)
  refine ⟨fun w => (code a (rep w),g (U (rep w))),?_⟩
  intro m n eq
  have same : adjust a (rep m) = adjust a (rep n) := Linear.fixed a (congrArg Prod.fst eq)
  have pos : Realizes A A (U (rep m) * V (rep n)) :=
    sep (h _) (h _) (congrArg Prod.snd eq)
  have v : view A B (ints (U (rep m))) = view A B (ints (U (rep n))) :=
    compare (Williams.PositiveDelay.lag_iff.mpr (h _)) (Williams.PositiveDelay.lag_iff.mpr (h _))
      (by rw [← ints_mul]; exact natural_iff.mpr pos)
  rw [e,e,shift_view,shift_view,same] at v
  obtain ⟨t,j,p⟩ := dual (adjust a (rep n))
  have u : step (adjust a (rep n)) (state B (rep m)) =
      step (adjust a (rep n)) (state B (rep n)) := by
    rw [act,act]
    exact Subtype.ext v
  exact (er m).symm.trans (((undo p).injective u).trans (er n))

def stateBits (u : ℕ) := u+(u*u+(degree u+0+1)*degree u*u)

theorem card_states (ra : Recurrent A) (a : Frame A r q) (hq : 0<q) (B : Matrix J J ℕ) :
    Finite (Space A B r q) ∧ Forms.Fits (Nat.card (Space A B r q)) (stateBits (Fintype.card I)) := by
  obtain ⟨f,h⟩ := inject_profiles Timing.primitive_realization ra a hq B
  let _ := Fintype.ofInjective f h
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card]
  apply le_trans (Fintype.card_le_of_injective f h)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool]
  let u := Fintype.card I
  have j := ((Forms.count (degree u)).add Forms.oneBit).pow (degree u)
  have v := (show Forms.Fits (2^(u*u)) (u*u) from le_rfl).mul (j.pow u)
  exact (Nat.mul_le_mul_left _ (cardinal I)).trans
    ((show Forms.Fits (2^u) u from le_rfl).mul v)

end WilliamsSSE.Paper.Comparisons
end
