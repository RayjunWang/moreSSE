import Paper.RegisterSeries

/-! # Arithmetic in polynomially presented orders -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Module
variable {E F : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
  [∀ x, Ring (F x)] [∀ x, Algebra ℚ (F x)]
  {s t r : X → ℕ} {o : ∀ x, Basis (Fin (s x)) ℚ (E x)}
  {b : ∀ x, Basis (Fin (t x)) ℚ (F x)}
  {z w e f : ∀ x, E x} {Λ : ∀ x, Subring (E x)} {Ω : ∀ x, Subring (F x)}
  {π : ∀ x, E x →+* F x}

structure OrderData (Γ : View X) {s : X → ℕ} {E : X → Type}
    [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
    (Λ : ∀ x, Subring (E x)) (o : ∀ x, Basis (Fin (s x)) ℚ (E x)) : Prop where
  size : Short Γ s
  integral : ∀ x, Forms.Integral (Λ x).toAddSubgroup (o x)
  product : ∃ r, Small Γ.size r ∧ ∀ x, Forms.ProductBound (o x) (r x)

theorem OrderData.after (d : OrderData Γ Λ o) (v : Y → X) :
    OrderData (Γ.after v) (fun y => Λ (v y)) (fun y => o (v y)) := by
  obtain ⟨r,t,q⟩ := d.product
  exact ⟨d.size.after v,fun _ => d.integral _,_,t.after v,fun _ => q _⟩

theorem OrderData.limited (d : OrderData Γ Λ o) (p : Small Γ.size a)
    (h : ∀ x, z x ∈ Λ x) (l : ∀ x, Corner.limited (o x) (a x) (z x)) :
    Coordinates Γ o z := .limit p d.integral h l

theorem OrderData.mul (d : OrderData Γ Λ o) (p : Coordinates Γ o z) (q : Coordinates Γ o w) :
    Coordinates Γ o (fun x => z x*w x) := by
  obtain ⟨r,t,u⟩ := d.product
  apply Coordinates.change (b:=o) d.size p (fun x => AddMonoidHom.mulRight (w x))
  intro Y v i
  apply Coordinates.change (b:=fun y => o (v y)) (d.size.after v) (q.after v)
    (fun y => AddMonoidHom.mulLeft (o (v y) (i y)))
  intro Z l j
  refine (d.after (v ∘ l)).limited (t.after (v ∘ l)) (fun a => ?_) (fun a => ?_)
  · exact (Λ _).mul_mem ((d.integral _).1 _) ((d.integral _).1 _)
  · exact u _ (i (l a)) (j a)

end WilliamsSSE.Paper.Machine
end
