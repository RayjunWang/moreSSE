import Paper.NamedRep

/-! # A Boolean interface which checks the forward and reverse certificates -/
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

def specified (A : Mat m m) (B : Mat n n) (U : Mat m n) (V : Mat n m)
    (k c : ℕ) (xs : List (Request m n)) : Bool :=
  if h : LagSearch.lagCheck A B k U V=true then
    fixedAction ⟨U,V,k,c,LagSearch.lag_check_iff.mp h⟩ xs
  else false

theorem specified_iff (a : PrimitiveGraph A) (b : PrimitiveGraph B) (g : ¬ (m=1 ∧ A=1)) :
    specified A B U V k c xs=true ↔ Lag A B U V k ∧
      ∃ e : D B ≃ₗ[ℤ] D A, Ordered e ∧ Models e.toLinearMap U c ∧ By e xs := by
  unfold specified
  split
  next h =>
    let x : Rep A B := ⟨U,V,k,c,LagSearch.lag_check_iff.mp h⟩
    constructor
    · intro t
      exact ⟨x.lag,_,ordered_equiv (action x),rep_models x,
        (fixed_iff a b g x (ordered_equiv (action x)) (rep_models x)).mp t⟩
    rintro ⟨_,e,o,l,t⟩
    exact (fixed_iff a b g x o l).mpr t
  next h =>
    simp only [LagSearch.lag_check_iff] at h
    simp only [h,false_and,Bool.false_eq_true]

theorem representable (a : PrimitiveGraph A) (b : PrimitiveGraph B) (g : ¬ (m=1 ∧ A=1))
    (o : Ordered e) : ∃ x : Rep A B, Models e.toLinearMap x.U x.a ∧
      ∀ xs, fixedAction x xs=true ↔ By e xs := by
  obtain ⟨x,h⟩ := o.representative
  exact ⟨x,h,fun _ => fixed_iff a b g x o h⟩

end WilliamsSSE.Paper.Named
end
