import Paper.TimeBisect

/-! # Integral weights and the scalar normalization -/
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
theorem Table.sample (p : Table D fun x => ints (A x)) (q : Signed Γ z) (r : Can Γ h) :
    Table D fun x => PerronTest.sample (A x) (z x) (h x) := by
  intro Y Δ v i j a b
  have c := Signed.natural (r.pull v)
  exact ((Signed.choose (a.eq b) (q.pull v) (.lit 0)).sub ((p v b a).mul c)).add c

theorem Table.weighted (p : Table D fun x => ints (A x)) (q : Signed Γ z) (r : Can Γ h) :
    Column D fun x => PerronTest.weighted (A x) (z x) (h x) := by
  intro Y Δ v j c
  have w := (p.sample q r).pull v
  refine w.det.mul ((w.replace c ?_).det)
  intro Z Θ g _ _
  exact Signed.natural (r.pull (v.comp g))

theorem Table.scale (p : Table D fun x => ints (A x)) (q : Signed Γ z) (r : Can Γ h)
    (s : Brief Γ L) : Signed Γ fun x => scaleInt (A x) (h x) (z x) (L x) :=
  (q.pow s).mul (p.sample q r).det.square

end WilliamsSSE.Paper.Fast
end
