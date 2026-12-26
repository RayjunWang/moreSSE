import Paper.ForwardVector

/-! # The signed comparison in the positive Dennis–Stein basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forward
open Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat Chain)
open Periods Orbits Stationary Decoration
variable {m n l N K : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l}
  {g : D A ≃ₗ[ℤ] D B} {f : D B ≃ₗ[ℤ] D C}

/-- Raw phase differences are positive in this change of basis. -/
def symbols (h : 0 < N) (v : SG.Vector N) := Obstruction.read h (-v)

open Williams.Restriction.Truncation Williams.Layer
theorem basis (h : 0 < N) (i : ℕ) (e : 0 < i) :
    (symbols h (SG.rotation N (i+1) 1)).toMul.val =
      Symbols.ds (tau N ^ i) (tau N) (geometric (tau N * tau N ^ i) N) :=
  Layers.symbol_basis h i e

def delta (h : 0 < N) (s : StationaryIso g) (p : Plan.Match N A B) :=
  Obstruction.delta h s fun i => (p i).symm

def omegaClass (h : 0 < N) (s : StationaryIso g) := Obstruction.omegaClass h s

theorem inverse (h : 0 < N) (s : StationaryIso g) (p : Plan.Match N A B) :
    delta h s p = -Obstruction.delta h (back s) p := by
  unfold delta Obstruction.delta
  erw [Plan.value_inverse (SG.plan N) p,reverse_cost s,← map_neg]
  congr 1
  abel

theorem comparison {v : SG.Vector N} (h : 0 < N) (s : StationaryIso g)
    (w : WordValue N g v) (p : Plan.Match N A B) :
    delta h s p = symbols h ((SG.plan N).value p) - symbols h v := by
  rw [inverse,Obstruction.delta,← vector_unique w (vector_spec N (back s))]
  simp only [symbols,map_sub,map_neg]
  abel

theorem quotient (h : 0 < N) (s : StationaryIso g) (p : Plan.Match N A B) :
    (QuotientAddGroup.mk (delta h s p) : Obstruction.Values h B) = omegaClass h s :=
  Obstruction.quotient h s _

theorem modulo {v : SG.Vector N} (h : 0 < N) (s : StationaryIso g)
    (w : WordValue N g v) :
    omegaClass h s = QuotientAddGroup.mk (-(symbols h v)) := by
  rw [omegaClass,Obstruction.omegaClass,symbols,word_eq s w,neg_neg,map_neg]

end WilliamsSSE.Paper.Forward
end
