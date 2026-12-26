import Paper.RegisterRecover
import Paper.CornerFrame

/-! # Reading rational lattice coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Module
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℚ (V x)]
  {o : ∀ x, Basis (Fin (n x)) ℚ (V x)} {z w : ∀ x, V x}
  {Λ : ∀ x, AddSubgroup (V x)}

theorem Ratio.fits {q : X → ℚ} (p : Small Γ.size a)
    (h : ∀ x, ∃ z : ℤ, q x=z) (k : ∀ x, |q x|≤(a x:ℚ)) : Ratio Γ q := by
  apply Ratio.small p
  intro x
  obtain ⟨z,t⟩ := h x
  refine ⟨z,t,?_⟩
  have v := k x
  rw [t] at v
  have w : |z| ≤ (a x : ℤ) := by exact_mod_cast v
  rwa [← Int.natCast_natAbs,Int.ofNat_le] at w

def Coordinates (Γ : View X) {n : X → ℕ} {V : X → Type}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℚ (V x)]
    (o : ∀ x, Basis (Fin (n x)) ℚ (V x)) (z : ∀ x, V x) : Prop :=
  ∀ ⦃Y : Type⦄ (v : Y → X) (i : ∀ y, Fin (n (v y))),
    Ratio (Γ.after v) (fun y => (o (v y)).repr (z (v y)) (i y))

namespace Coordinates

theorem congr (h : Coordinates Γ o z) (e : ∀ x, z x=w x) : Coordinates Γ o w := funext e ▸ h

theorem after (h : Coordinates Γ o z) (v : Y → X) :
    Coordinates (Γ.after v) (fun y => o (v y)) (fun y => z (v y)) :=
  fun _ u i => h (v ∘ u) i

theorem limit (p : Small Γ.size a)
    (u : ∀ x, Forms.Integral (Λ x) (o x)) (h : ∀ x, z x ∈ Λ x)
    (l : ∀ x i, |(o x).repr (z x) i| ≤ (a x:ℚ)) : Coordinates Γ o z :=
  fun _ v i => Ratio.fits (p.after v) (fun y => (u _).2 _ (h _) (i y)) (fun y => l _ (i y))

theorem floor (h : Coordinates Γ o z) (u : ∀ x, Forms.Integral (Λ x) (o x))
    (p : ∀ x, z x ∈ Λ x) (i : ∀ x, Fin (n x)) :
    Brief Γ (fun x => ⌊(o x).repr (z x) (i x)⌋) :=
  (h id i).floor fun x => (u x).2 _ (p x) _

end Coordinates

end WilliamsSSE.Paper.Machine
end
