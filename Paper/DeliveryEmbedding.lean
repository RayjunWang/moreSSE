import Paper.DeliveryColumns

/-! # Recovering coordinates of a long matrix from an injective presentation -/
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
open Matrix Williams.PositiveDelay WilliamsSSE.Filtered
variable {J : X → Type} [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)]
  {d : X → ℕ} {ι : ∀ x, E x →ₗ[ℚ] Matrix (J x) (J x) ℚ}
  {W : ∀ x, Fin (s x) → Matrix (J x) (J x) ℤ}
  {C : ∀ x, Matrix (J x) (J x) ℤ}

structure Model (Γ : View X) {E : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
    {s : X → ℕ} {J : X → Type} [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)]
    (o : ∀ x, Basis (Fin (s x)) ℚ (E x))
    (ι : ∀ x, E x →ₗ[ℚ] Matrix (J x) (J x) ℚ) (d : X → ℕ)
    (W : ∀ x, Fin (s x) → Matrix (J x) (J x) ℤ) : Prop where
  size : Few Γ J
  scale : Small Γ.size d
  pos : ∀ x, 0 < d x
  inj : ∀ x, Function.Injective (ι x)
  table : Stored Γ (fun x => stacked (W x))
  eq : ∀ x i, up (W x i) = (d x:ℚ) • ι x (o x i)

theorem Model.recover (g : Model Γ o ι d W) (p : OrderData Γ Λ o) (t : ∀ x, z x ∈ Λ x)
    (r : Stored Γ C) (v : ∀ x, up (C x)=(d x:ℚ) • ι x (z x)) : Coordinates Γ o z := by
  let F (x : X) := Matrix.of fun i (_ : Unit) => ⌊(o x).repr (z x) i⌋
  have s : Stored Γ (fun x => stacked (W x)*F x) := by
    have l : Stored Γ (fun x => Matrix.of (fun ij : J x × J x => fun _ : Unit => C x ij.1 ij.2)) :=
      fun _ a i _ => r a (fun y => (i y).1) (fun y => (i y).2)
    exact l.congr fun x => (stacked_solution (g.eq x) (v x) (p.integral x) (t x)).symm
  have e : Stored Γ F := g.table.unique (Few.prod g.size g.size) (Few.fin p.size) s
    (fun x => stacked_unique (g.inj x) (g.pos x) (g.eq x))
  intro Y a i
  refine (Ratio.integer (e a i (fun _ => ()))).congr ?_
  intro y
  obtain ⟨b,h⟩ := (p.integral _).2 _ (t _) (i y)
  rw [show F (a y) (i y) () = ⌊(o (a y)).repr (z (a y)) (i y)⌋ from rfl,h,Int.floor_intCast]

end WilliamsSSE.Paper.Machine
end
