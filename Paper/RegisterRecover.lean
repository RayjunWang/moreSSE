import Paper.RegisterInner

/-! # Reading delayed reverse matrices and unique solutions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {I J K L : X → Type} {r s : X → ℤ}
  {U V : ∀ x, Matrix (I x) (J x) ℤ} {W : ∀ x, Matrix (J x) (K x) ℤ}
open Matrix
variable {m k : X → ℕ} {A : ∀ x, Pivot.Z (m x) (n x)}

theorem Stored.exact (h : Stored Γ V) (g : Brief Γ r) (n : ∀ x, r x≠0)
    (e : ∀ x, V x=r x • U x) : Stored Γ U := by
  refine (h.divide g).congr fun x => ?_
  rw [e]
  ext i j
  exact Int.mul_ediv_cancel_left _ (n x)

variable [∀ x, Fintype (I x)] [∀ x, Fintype (J x)]

theorem Stored.reverse {B : ∀ x, Matrix (J x) (I x) ℤ}
    (i : Few Γ I) (j : Few Γ J) (h : Stored Γ U)
    (l : Stored Γ (fun x => U x*B x)) (r : Stored Γ (fun x => B x*U x)) :
    Stored Γ (fun x => B x*U x*B x) := by
  obtain ⟨Z,c,p,q,d,t⟩ := h.inner i j
  refine (((r.mul p j).mul l i)).exact q d ?_
  intro x
  rw [Matrix.mul_assoc (B x) (U x),Matrix.mul_assoc (B x),
    ← Matrix.mul_assoc _ (U x),t x,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

theorem Stored.unique
    (i : Few Γ I) (j : Few Γ J) (h : Stored Γ U)
    (l : Stored Γ (fun x => U x*W x))
    (e : ∀ x (P Q : Matrix (J x) (K x) ℤ), U x*P=U x*Q → P=Q) :
    Stored Γ W := by
  obtain ⟨Z,c,p,q,d,t⟩ := h.inner i j
  refine (p.mul l i).exact q d ?_
  intro x
  apply e x
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,t x,Matrix.smul_mul,Matrix.mul_smul]

end WilliamsSSE.Paper.Machine
end
