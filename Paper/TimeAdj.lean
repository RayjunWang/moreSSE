import Paper.TimeCoeff

/-! # Adjugates and exact quotients -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset IntegralDet
open Machine (Board front front_zero front_next front_bound front_last)
variable {m k : X → ℕ} {A : ∀ x, Board (n x)}

theorem Entries.adj (h : Entries Γ A)
    (p : Brief Γ n) :
    Entries Γ fun x => (A x).adjugate := by
  intro Y Δ v i j r s
  let B (y : Y) := (A (v y)).updateRow (j y) (Pi.single (i y) 1)
  have w : Entries Δ B := by
    intro Z Θ q a b g k
    refine (Signed.choose (g.eq (s.pull q))
      (Signed.choose (k.eq (r.pull q)) (.lit 1) (.lit 0))
      (h (v.comp q) g k)).congr fun z => ?_
    simp only [B,updateRow_apply,Pi.single_apply]
    rfl
  exact (w.det (p.pull v)).congr fun y => (adjugate_apply ..).symm

theorem Entries.divide {m : X → ℕ} {B : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}
    {g : X → ℤ} (q : Entries Γ B) (r : Signed Γ g) :
    Entries Γ fun x => (B x).map (fun z => z/g x) := by
  intro Y Δ v i j s t
  exact (q v s t).div (r.pull v)

theorem Entries.coords {m : X → ℕ} {B : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}
    (w : Entries Γ A) (v : Entries Γ B)
    (p : Brief Γ n) :
    Entries Γ fun x => ((A x).adjugate*B x).map (fun z => z/(A x).det) :=
  ((w.adj p).mul v p).divide (w.det p)

end WilliamsSSE.Paper.Fast
end
