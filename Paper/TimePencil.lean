import Paper.TimeJudge

/-! # Bisection comparisons use only integer determinants -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest
open Matrix Williams.PositiveDelay
variable {I : X → Type} {D : Labels Γ I} {A : ∀ x, Matrix (I x) (I x) ℕ}
  {z : X → ℤ} {k m t h L : X → ℕ}
variable [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]

omit [∀ x, Fintype (I x)] in
theorem Table.pencil (p : Table D fun x => ints (A x)) (q : Can Γ t) (r : Can Γ h) :
    Table D fun x => integerPencil (A x) (t x) (h x) := by
  intro Y Δ v i j a b
  have c := Signed.choose (a.eq b) (.lit 1) (.lit 0)
  refine (((Signed.natural (q.pull v)).mul c).sub
    ((Signed.natural (r.pull v)).mul (p v a b))).congr fun y => ?_
  simp only [integerPencil,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,one_apply]

theorem Table.above (p : Table D fun x => ints (A x)) (q : Can Γ t) (r : Can Γ h) :
    Test Γ fun x => PerronTest.above (A x) (t x) (h x) = true := by
  let M x := integerPencil (A x) (t x) (h x)
  have w := p.pencil q r
  have y : Test Γ (fun x => ∀ j, 0 ≤ (M x).det * ((M x).updateCol j (fun _ => 1)).det) := by
    apply D.all
    intro Y Δ v j a
    apply (Signed.lit 0).le
    refine (w.det.pull v).mul (((w.pull v).replace a ?_).det)
    intro Z Θ g _ _
    exact Signed.lit 1
  exact ((w.det.eq (.lit 0)).not.and y).congr fun _ => decide_eq_true_iff.symm

end WilliamsSSE.Paper.Fast
end
