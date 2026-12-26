import Paper.ComparisonPowers
import Paper.ComparisonStates

/-! # The image of the action has no more elements than the space of profiles -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {I : Type} [Fintype I] [LinearOrder I] {A : Matrix I I ℕ}
  {q k m n p l : ℕ} {g : I → ℕ} {X Y Z U V W : Matrix I I ℤ}
  {B C : Matrix I I ℕ}
variable {P : Type} [PartialOrder P] [DecidableEq P] {r : I → P}
variable [Fintype P] {G : Type} [Group G] {J : Type} [Fintype J] {D : Matrix J J ℕ}

def functionAt (D : Matrix J J ℕ) (x : endos A r q) :=
  (Linear.image A D r q x).unop

omit [Fintype P] [DecidableEq P] in
theorem regular (D : Matrix J J ℕ) (x : endos A r q) :
    functionAt D x (state D 1)=state D x := by
  change step x (state D 1)=_
  rw [act,one_mul]

theorem determined (ra : Components.Recurrent A) (b : 0<q) (a : Linear.Frame A r q)
    (x y : endos A r q)
    (h : functionAt D x (state D 1) = functionAt D y (state D 1)) :
    functionAt D x=functionAt D y := by
  apply Equiv.ext
  intro w
  obtain ⟨z,rfl⟩ := Linear.onto A D r q w
  have e (x y : endos A r q) : Commute (functionAt D x) (functionAt D y) := commute ra b a D _ _
  rw [← regular D z,← Equiv.Perm.mul_apply,(e x z).eq,
    Equiv.Perm.mul_apply,h,← Equiv.Perm.mul_apply,(e z y).eq,
    Equiv.Perm.mul_apply]

theorem range_size (ra : Components.Recurrent A) (b : 0<q) (a : Linear.Frame A r q)
    (φ : G →* Equiv.Perm (Linear.Space A D r q))
    (h : ∀ x, ∃ v, φ x=functionAt D v) :
    Finite φ.range ∧ Nat.card φ.range ≤ 2^Comparisons.stateBits (Fintype.card I) ∧
      ∀ u v : φ.range, Commute u v := by
  have e (z : φ.range) : ∃ v, (z:Equiv.Perm (Linear.Space A D r q))=functionAt D v := by
    obtain ⟨x,w⟩ := z.property
    rw [← w]
    exact h x
  obtain ⟨f,t⟩ := Comparisons.card_states ra a b D
  let _ := f
  refine ⟨inferInstance,?_,?_⟩
  · let ev (z : φ.range) := (z : Equiv.Perm (Linear.Space A D r q)) (state D 1)
    apply le_trans _ t
    apply Nat.card_le_card_of_injective ev
    intro u v y
    obtain ⟨x,l⟩ := e u
    obtain ⟨z,m⟩ := e v
    apply Subtype.ext
    unfold ev at y
    rw [l,m] at y ⊢
    exact determined ra b a x z y
  · intro u v
    obtain ⟨x,l⟩ := e u
    obtain ⟨z,m⟩ := e v
    apply Subtype.ext
    change (u:Equiv.Perm (Linear.Space A D r q)) * (v:Equiv.Perm (Linear.Space A D r q)) = (v:Equiv.Perm (Linear.Space A D r q)) * (u:Equiv.Perm (Linear.Space A D r q))
    rw [l,m]
    exact commute ra b a D _ _

end WilliamsSSE.Paper.Comparison
end
