import Paper.TimeStationary

/-! # The decision algorithm for Corollary 20.4 -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams.PositiveDelay
variable {m l t r : X → ℕ} {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {R : ∀ x, Pivot.Z (m x) (n x)} {V : ∀ x, Pivot.Z (n x) (m x)}

theorem Entries.lagTest (p : Entries Γ fun x => ints (A x)) (q : Entries Γ fun x => ints (B x))
    (w : Entries Γ R) (u : Brief Γ m) (s : Brief Γ n)
    (v : Brief Γ a) (y : Brief Γ b) (z : Brief Γ r) :
    Test Γ fun x => PosLag.lagTest (A x) (B x) (R x) (a x) (b x) (r x) = true := by
  have j := s.frontBits y z
  have W := w.trim q s
  have U := p.reverse q W u s j
  have e := p.checkSigned q W U u s (u.lag s j)
  have f := p.checkColumns W u s v j
  have g := q.checkColumns U s u y (u.numeratorBits s j v y)
  exact (e.and (f.and g)).congr fun _ => by simp only [PosLag.lagTest,Bool.and_eq_true]

theorem Entries.lagPossible (p : Entries Γ fun x => ints (A x)) (q : Entries Γ fun x => ints (B x))
    (w : Entries Γ R) (u : Brief Γ m) (s : Brief Γ n) :
    Test Γ fun x => IntegerAlgorithm.lagPossible (A x) (B x) (R x) = true := by
  refine (p.lagTest q w u s (p.bitBound u u) (q.bitBound s s) (w.bitBound u s)).congr
    fun x => ?_
  rw [IntegerAlgorithm.lagPossible,IntegerAlgorithm.delayed_eq]

theorem Entries.posLag (p : Entries Γ fun x => ints (A x)) (q : Entries Γ fun x => ints (B x))
    (w : Entries Γ R) (u : Brief Γ m) (s : Brief Γ n) :
    Test Γ fun x => PosLag.Possible (A x) (B x) (R x) :=
  (p.lagPossible q w u s).congr fun _ => IntegerAlgorithm.lagPossible_iff ..

end WilliamsSSE.Paper.Fast
end
