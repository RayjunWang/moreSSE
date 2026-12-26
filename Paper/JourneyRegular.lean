import Paper.JourneyPick

/-! # Choosing a nonsingular endpoint for a primitive input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m d r k l u v b c h : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {i j : ∀ x, Point (m x) (b x)}

theorem invertible : Checkable (fun _ M => M.det ≠ 0) := by
  intro X Γ m F a h
  exact ((h.det a.can a.short).eq (.lit 0)).not

theorem pick_regular (a : Data Γ A c) (t : ∀ x, 0<m x) :
    ∃ w : Pick Γ (fun x => radius (m x) (c x)) False (fun x => ints (A x)),
      ∀ x, (w.matrix x).det≠0 := by
  have d : Qty Γ m := ⟨a.order,a.dim⟩
  refine pick d (d.radius ⟨a.bits,a.width⟩) a.table invertible (fun x => ready ?_ (t x))
  intro i j
  rw [ints_apply,Int.natAbs_natCast]
  exact a.bound x _ _

end Journey

end WilliamsSSE.Paper.Machine
end
