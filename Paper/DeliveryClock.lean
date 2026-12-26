import Paper.DeliveryFind

/-! # Computing the clock and the stable projection in the filtered basis -/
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
open StableOrder
variable {T U : ∀ x, Matrix (J x) (J x) ℤ}
  {ρ : ∀ x, E x →ₐ[ℚ] Matrix (J x) (J x) ℚ} {P : ∀ x, E x}
  {q i k : X → ℕ}

theorem Model.clock (g : Model Γ o (fun x => (ρ x).toLinearMap) d W)
    (p : OrderData Γ Λ o) (m : ∀ x, StableOrder.clock (z x) (P x) ∈ Λ x)
    (t : Stored Γ T) (c : Stored Γ C) (h : ∀ x, up (T x)=ρ x (z x))
    (v : ∀ x, up (C x)=(d x:ℚ) • ρ x (P x)) :
    Coordinates Γ o (fun x => StableOrder.clock (z x) (P x)) := by
  refine g.recover p m ((t.mul c g.size).add
    ((Stored.one.smul (Brief.natural g.scale)).sub c)) ?_
  intro x
  change up _=(d x:ℚ) • ρ x (StableOrder.clock (z x) (P x))
  rw [map_add,map_mul,h,v,map_sub,map_zsmul,map_one,StableOrder.clock,map_add,map_mul,map_sub,map_one,
    Matrix.mul_smul,smul_add,smul_sub,← Int.cast_smul_eq_zsmul ℚ,Int.cast_natCast,v]

theorem Model.stable (g : Model Γ o (fun x => (ρ x).toLinearMap) d W)
    (p : OrderData Γ Λ o) (c : Stored Γ C)
    (v : ∀ x, up (C x)=(d x:ℚ) • ρ x (P x)) (h : Coordinates Γ o z) :
    Recorded Γ (fun x => watch (ρ x) (P x) (z x)) := by
  have w := Recorded.scaled (.natural g.scale) g.pos c v
  exact (w.mul (g.observe p.size h) g.size).congr fun x =>
    (map_mul (ρ x) (P x) (z x)).symm

theorem Model.output (g : Model Γ o (fun x => (ρ x).toLinearMap) d W)
    (p : OrderData Γ Λ o) (c : Stored Γ C)
    (v : ∀ x, up (C x)=(d x:ℚ) • ρ x (P x)) (h : Coordinates Γ o z)
    (t : Stored Γ T) (e : ∀ x, up (U x)=up (T x)*watch (ρ x) (P x) (z x)) :
    Stored Γ U := by
  have w := g.stable p c v h
  exact ((Recorded.integer t).mul w g.size).integral fun x i j =>
    (congrArg (fun A => A i j) (e x)).symm

end WilliamsSSE.Paper.Machine
end
