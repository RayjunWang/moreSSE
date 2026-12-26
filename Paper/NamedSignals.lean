import Paper.NamedConsistent

/-! # Period independence for products and inverse shifts -/
set_option autoImplicit false
noncomputable section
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
open scoped Fin.CommRing Fin.NatCast
variable {l : ℕ} [NeZero l] {x : Point d A} {y : Point l A} {f : Moves A B}

theorem raw_same (w : Raw A B U f) : Respects f := by
  induction w with
  | step p q => exact change_same p q
  | join _ _ ih ig =>
    intro d l _ _ x y h
    exact ig (ih h)

theorem delayed_same (w : Delayed A B k U f) : Respects f := by
  intro d l _ _ x y h j
  have t := raw_same w h (j-k)
  change ((f d).functor x).val ((((j-(k:ℤ)):ℤ) : Fin d) + ((k:ℤ):Fin d)) =
    ((f l).functor y).val ((((j-(k:ℤ)):ℤ) : Fin l) + ((k:ℤ):Fin l)) at t
  rw [Int.cast_sub,sub_add_cancel,Int.cast_sub,sub_add_cancel] at t
  exact t

theorem fit_other {v : Signal l m} (h : ∀ j : ℤ, v (j:Fin l) = x.val (j:Fin d)) :
    Fits A v := by
  intro i
  have a := h i.val
  have b := h ((i.val:ℤ)+1)
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_one,Fin.cast_val_eq_self] at a b
  rw [a,b]
  exact x.property (i.val:Fin d)

end WilliamsSSE.Paper.Named
end
