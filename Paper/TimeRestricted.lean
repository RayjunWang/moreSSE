import Paper.TimeWeighted

/-! # Sampling a shifted column along an indexed subfamily -/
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

def Locate (D : Labels Γ I) {n : X → ℕ} (ι : ∀ x, I x → Fin (n x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, I (v y)},
    Known (D.pull v) i → Index Δ (fun y => ι (v y) (i y))

omit [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)] in
theorem Locate.pull (p : Locate D ι) (v : Query Δ Γ) :
    Locate (D.pull v) (fun y => ι (v y)) := by
  intro Z Θ g i t
  exact p (v.comp g) t

omit [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)] in
theorem Locate.restrict (p : Locate D ι) (u : Values Γ w) :
    Column D (fun x => w x ∘ ι x) := by
  intro Y Δ v i t
  exact u v (p v t)

theorem Entries.natPower (p : Entries Γ fun x => ints (B x)) (q : Brief Γ k)
    (t : Brief Γ n) : Entries Γ fun x => ints (B x ^ k x) :=
  (p.pow q t).congr fun _ => (ints_pow ..).symm

theorem Entries.shift (p : Entries Γ fun x => ints (B x)) (u : Values Γ w)
    (q : Brief Γ k) (t : Brief Γ n) :
    Values Γ fun x => shifted (B x) (w x) (k x) :=
  (p.natPower q t).applyVec u t

theorem Table.data (p : Table D fun x => ints (A x)) (q : Signed Γ z) (r : Can Γ h)
    (y : Entries Γ fun x => ints (B x)) (s : Values Γ w) (l : Locate D ι)
    (t : Brief Γ n) (j : Brief Γ L) :
    Samples Γ fun x => scalarData (A x) (h x) (z x) (B x) (w x) (ι x) (L x) := by
  intro Y Δ v i a
  have b := (p.weighted q r).pull v
  have d := (l.pull v).restrict ((y.pull v).shift (s.pull v) a (t.pull v))
  exact (((q.pull v).pow ((j.pull v).sub a.can)).mul (b.dot d)).mul
    ((Signed.natural (r.pull v)).pow a)

end WilliamsSSE.Paper.Fast
end
