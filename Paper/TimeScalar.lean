import Paper.TimeZero

/-! # Polynomial-time scalar and phase decisions -/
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

theorem Table.scalar (p : Table D fun x => ints (A x))
    (y : Entries Γ fun x => ints (B x)) (s : Values Γ w) (l : Locate D ι)
    (t : Brief Γ n) (r : Brief Γ a) (u : Brief Γ b) (j : Brief Γ c) :
    Test Γ fun x => scalarTest (A x) (B x) (w x) (ι x) (a x) (b x) (c x) = true := by
  have d := D.card
  have N := t.order
  have M := d.radius j.exp
  have k := d.steps N r u j
  have z := Signed.natural (p.root M k)
  have L := (Brief.lit 2).mul N
  have v := p.data z k.exp y s l t L
  exact v.judge (p.scale z k.exp L) d M k.exp N (L.add ((Brief.lit 2).mul d))
    (d.sampleSize N r u j)

theorem Table.phase (p : Table D fun x => ints (A x))
    (y : Entries Γ fun x => ints (B x)) (s : Values Γ w) (l : Locate D ι)
    (t : Brief Γ n) (r : Brief Γ a) (u : Brief Γ b) (j : Brief Γ c) :
    Test Γ fun x => phaseTest (A x) (B x) (w x) (ι x) (a x) (b x) (c x) = true := by
  refine ((l.zeroTest y s t).or (p.scalar y s l t r u j)).congr fun _ => ?_
  simp only [phaseTest,Bool.or_eq_true]

end WilliamsSSE.Paper.Fast
end
