import Paper.JourneyBoth

/-! # Polynomial space on arbitrary families of explicitly readable inputs -/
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

open Journey

theorem unrestricted (z : Can Γ Γ.size) (a : Data Γ A η) (b : Data Γ B k) :
    Test Γ fun x => Subdivision.SSE (A x) (B x) := by
  have i : Qty Γ m := ⟨a.order,a.dim⟩
  have j : Qty Γ n := ⟨b.order,b.dim⟩
  have d := i.total ⟨a.bits,a.width⟩
  have e := j.total ⟨b.bits,b.width⟩
  have t := d.add e
  obtain ⟨m',A',h,r,u⟩ := live_data a t.short t.can (fun _ => Nat.le_add_right _ _)
  obtain ⟨n',B',q,s,v⟩ := live_data b t.short t.can (fun _ => Nat.le_add_left _ _)
  exact (recurrent_test prescribed z h q r s).congr fun x =>
    ⟨fun g => ((u x).join g).join (v x).rev,fun g => ((u x).rev.join g).join (v x)⟩

theorem explicit_test (z : Can Γ Γ.size) (a : Data Γ A η) (b : Data Γ B k) :
    Test Γ fun x => WilliamsSSE.SSE ⟨_,A x⟩ ⟨_,B x⟩ :=
  (unrestricted z a b).congr fun x => (finite_chain ⟨m x,A x⟩ ⟨n x,B x⟩).symm

end WilliamsSSE.Paper.Machine
end
