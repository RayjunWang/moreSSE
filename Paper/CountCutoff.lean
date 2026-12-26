import Paper.CountMembership

/-! # Access and polynomial size of the primitive cutoff -/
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
open Finset WilliamsSSE.Periods
variable {N d : X → ℕ} {F : ∀ x, SG.Vector (N x)}

theorem cutoff_access (a : Can Γ m) (s : Short Γ m) (z : ∀ x, 0<m x) :
    Can Γ (fun x => Prescription.compareLevel (m x)) ∧
    Short Γ (fun x => Prescription.compareLevel (m x)) := by
  let k := fun x => m x*m x+m x*m x
  have d : Can Γ k := (a.mul a).add (a.mul a)
  have p : Short Γ k := (s.mul s).add (s.mul s)
  have l : Can Γ fun x => Nat.log 2 (k x) :=
    ((d.read.log (fun x => Nat.add_pos_left (Nat.mul_pos (z x) (z x)) _)).sub (.lit 1)).congr
      fun _ => Nat.add_sub_cancel _ _
  have b : Short Γ (fun x => Nat.log 2 (k x)) := p.mono fun x => Nat.log_le_self _ _
  exact ⟨((Can.lit 2).mul (l.add (.lit 4))).mul ((Can.lit 2).mul d),
    ((Short.const 2).mul (b.add (.const 4))).mul ((Short.const 2).mul p)⟩

end WilliamsSSE.Paper.Machine
end
