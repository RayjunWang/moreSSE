import Paper.TimeRestricted

/-! # The test for a zero observation window -/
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
variable {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {w : ∀ x, Fin (n x) → ℤ} {ι : ∀ x, I x → Fin (n x)} {c : X → ℕ}

theorem Brief.order (p : Brief Γ n) : Brief Γ (fun x => Fintype.card (Fin (n x))) :=
  p.congr fun _ => (Fintype.card_fin _).symm

omit [∀ x, DecidableEq (I x)] in
theorem Locate.zeroTest (l : Locate D ι)
    (y : Entries Γ fun x => ints (B x)) (s : Values Γ w) (t : Brief Γ n) :
    Test Γ fun x => PerronTest.zeroTest (B x) (w x) (ι x) = true := by
  have u : Test Γ fun x => ∀ i : Fin (Fintype.card (Fin (n x))), ∀ j,
      shifted (B x) (w x) (Fintype.card (Fin (n x))+i.val) (ι x j) = 0 := by
    apply t.order.allFin
    intro Y Δ v i a
    have q := t.order.pull v
    have b := (y.pull v).shift (s.pull v) (q.add (a.brief q)) (t.pull v)
    apply (D.pull v).all
    intro Z Θ g j c
    exact (b g ((l.pull v) g c)).eq (.lit 0)
  exact u.congr fun _ => decide_eq_true_iff.symm

end WilliamsSSE.Paper.Fast
end
