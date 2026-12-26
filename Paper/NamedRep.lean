import Paper.NamedChoice

/-! # Converting between words and lag certificates on generators -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]
open Decoration
variable {xs : List (Request m n)} {e : D B ≃ₗ[ℤ] D A}

theorem raw_products {f : Moves A B} (w : Raw A B U f) :
    ∃ (k : ℕ) (V : Mat n m), Words.Products A B k U V := by
  induction w with
  | step p q => exact ⟨1,_,.step (product p) (product q)⟩
  | join _ _ h g =>
    obtain ⟨i,_,s⟩ := h
    obtain ⟨j,_,t⟩ := g
    exact ⟨i+j,_,s.join t⟩

theorem word_rep {f : Moves A B} (w : Delayed A B k U f) :
    ∃ x : Rep A B, x.U=U ∧ x.a=k := by
  obtain ⟨i,V,h⟩ := raw_products w
  exact ⟨⟨U,V,i,k,h.lag⟩,rfl,rfl⟩

theorem rep_models (x : Rep A B) : Models (equiv (action x)).toLinearMap x.U x.a :=
  x.models

theorem any_word (a : PrimitiveGraph A) (b : PrimitiveGraph B) (g : ¬ (m=1 ∧ A=1)) :
    variableAction A B xs=true ↔
      ∃ (k : ℕ) (P : Mat m n) (f : Moves A B), Delayed A B k P f ∧ Responds f xs := by
  rw [variable_iff a b g]
  constructor
  · rintro ⟨_,_,k,P,f,w,_,r⟩
    exact ⟨k,P,f,w,r⟩
  rintro ⟨k,P,f,w,r⟩
  obtain ⟨x,rfl,rfl⟩ := word_rep w
  exact ⟨_,ordered_equiv (action x),_,_,f,w,rep_models x,r⟩

end WilliamsSSE.Paper.Named
end
