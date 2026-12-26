import Paper.RegisterPrescribe

/-! # Integral right multiplication as a rational monoid action -/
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

open MulOpposite
section
variable {D : Type} [Ring D] [Algebra ℚ D] {k : ℕ}

def rightMap (o : Basis (Fin k) ℚ D) : Dᵐᵒᵖ →* Local.Mat k where
  toFun x := Local.coords o o (LinearMap.mulRight ℚ x.unop)
  map_one' := by
    have e : LinearMap.mulRight ℚ (1:D) = 1 := by ext; simp
    exact (congrArg (Local.coords o o) e).trans (Local.swap_self o)
  map_mul' x y := by
    rw [Local.coords_mul]
    congr 1
    ext a
    exact (mul_assoc a y.unop x.unop).symm

def rightTable (o : Basis (Fin k) ℚ D) (z : D) :=
  Forms.table o o (LinearMap.mulRight ℚ z)

theorem rightTable_eq (o : Basis (Fin k) ℚ D) (z : D) {B : Board k}
    (h : Forms.rational k B = rightMap o (op z)) : B = rightTable o z := by
  ext i j
  have t := Matrix.ext_iff.mpr h i j
  change (B i j : ℚ) = Local.coords o o (LinearMap.mulRight ℚ z) i j at t
  rw [Local.entries] at t
  change B i j=⌊o.repr (LinearMap.mulRight ℚ z (o j)) i⌋
  rw [← t,Int.floor_intCast]

theorem right_apply (o : Basis (Fin k) ℚ D) (x y : D) (i : Fin k) :
    o.repr (x*y) i = ∑ j, rightMap o (op y) i j * (o.repr x j) := by
  calc
    _ = o.coord i ((∑ j, o.repr x j • o j)*y) := by rw [o.sum_repr];rfl
    _ = _ := by
      simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]
      exact congrArg (· * o.repr x j) (Local.entries o o (LinearMap.mulRight ℚ y) i j).symm
end

def Action (Γ : View X) {E : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
    {s : X → ℕ} (o : ∀ x, Basis (Fin (s x)) ℚ (E x)) (z : ∀ x, E x) : Prop :=
  ∃ U : ∀ x, Board (s x), Compact Γ U ∧
    ∀ x, Forms.rational (s x) (U x)=rightMap (o x) (op (z x))

theorem Action.canonical (p : Action Γ o z) :
    Compact Γ (fun x => rightTable (o x) (z x)) ∧
      ∀ x, Forms.rational (s x) (rightTable (o x) (z x))=rightMap (o x) (op (z x)) := by
  obtain ⟨U,v,h⟩ := p
  have e (x) := rightTable_eq _ _ (h x)
  exact ⟨v.congr e,fun x => (congrArg (Forms.rational _) (e x).symm).trans (h x)⟩

end WilliamsSSE.Paper.Machine
end
