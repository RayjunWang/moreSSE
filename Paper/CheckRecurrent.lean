import Paper.CheckInitial

/-! # Decision on recurrent inputs from the prescribed-map subroutine -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
variable {m l k q u η : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}

theorem recurrent_test (v : Prescribed) (y : Can Γ Γ.size)
    (a : Data Γ A η) (b : Data Γ B η)
    (ra : ∀ x, Components.Recurrent (A x)) (rb : ∀ x, Components.Recurrent (B x)) :
    Test Γ fun x => Subdivision.SSE (A x) (B x) := by
  let P (x : X) := Subdivision.SSE (A x) (B x)
  let i := Query.incl Γ P
  let l (x : X) := m x+n x
  have c : Can Γ l := a.order.add b.order
  have d : Short Γ l := a.dim.add b.dim
  have e (x : X) : m x ≤ l x := Nat.le_add_right _ _
  have f (x : X) : n x ≤ l x := Nat.le_add_left _ _
  let r (x : X) := phase (ints (A x)^Linear.period (l x))
  have h (x : X) : Linear.Frame (A x) (r x) (Linear.period (l x)) :=
    Linear.standard (ShortLag.saturation (by simpa only [Fintype.card_fin] using e x) (ra x))
  obtain ⟨k,U,V,sk,su,sv,w⟩ := starts (a.pull i) (b.pull i) (fun x => ra x) (fun x => rb x)
    (c.pull i) (d.pull i) (fun x => e x) (fun x => f x) (fun x => x.property)
  refine discharge (P:=P) (F:=fun x => Accept (A x) (B x) (r x) (Linear.period (l x)))
    y a.order b.order a.dim b.dim sk su sv w ?_ ?_
  · rintro x _ _ _ ⟨_,_,_,_,g,_⟩
    exact g.sse
  intro Y Δ z U V k p w g
  exact matched_test v ((y.pull z).congr z.same) (a.pull z) (b.pull z) p w g
    (fun _ => ra _) (fun _ => rb _) (c.pull z) (d.pull z)
    (fun _ => e _) (fun _ => f _) (fun _ => h _)

end WilliamsSSE.Paper.Machine
end
