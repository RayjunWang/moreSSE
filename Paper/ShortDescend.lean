import Paper.ShortProject

/-!
# Lifting through a collapse in the specified coordinates
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {t : ℕ} {C : Mat l l} {r : Fin l → ℕ}
variable {M : Type} [AddCommGroup M] [Module Z M]
  (a : Cover A C r t) (c : Fin l → M)

namespace Cover

theorem descend (v : Layer a.loc r t n) (o : Ordered C r) (h : (a.advance v o).Lift c) :
    a.Lift c := by
  obtain ⟨w,f,z⟩ := h
  obtain ⟨u,p,k⟩ := recorded (a.factor v o) (a.copies v o)
    (a := c ∘ a.loc) (b := c ∘ v.p)
    (fun i _ => congrArg c (v.through i)) (fun _ j => False.elim (j trivial))
  refine ⟨_,f.join p,?_⟩
  intro d _ x i
  let y := (w d).functor x
  let b := (u d).functor y
  have g (j : Fin d) : v.g (b.val j).1 = (y.val j).1 := (k d y j).1
  have h₁ : v.p (y.val i).1 = (x.val i).1 := (z d x i).1
  have h₂ : a.number v (y.val i).1 (y.val (i+1)).1 (y.val i).2 = (x.val i).2 :=
    (z d x i).2
  change a.loc (b.val i).1 = (x.val i).1 ∧
    a.key (b.val i).1 (b.val (i+1)).1 (b.val i).2 = (x.val i).2
  refine ⟨by rw [← v.through,g,h₁],?_⟩
  have eq : a.localKey v (b.val i).1 (v.g (b.val (i+1)).1) (b.val i).2 =
      (y.val i).2 := (k d y i).2
  rw [← eq,← g i,← g (i+1),a.decode] at h₂
  exact ((a.at_old v o _ _).2 _ (b.property i)).symm.trans h₂

end Cover

end WilliamsSSE.Paper.ShortEdges
end
