import Paper.LocalityVector

/-! # Matched short edges give the unquotiented obstruction and its quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.PositiveDelay Williams.StationaryTriangles Williams.Components
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Bridge Matrix Polynomial Filter
open WilliamsSSE.Signed (Mat)
open Orbits Periods Transport Layers
variable {M : Type} [AddCommGroup M] [Module Z M]
  {m d n N k K : ℕ} {E : Mat m m} {J : Mat d d}
  {P Q : Matrix (Fin n) (Fin n) Z} {a b : Fin n → M} {e : Fin n ↪ ℕ}
  {a₀ : Fin m → M} {b₀ : Fin d → M} {π : Plan.Match N J E}

def comparisonValue (h : 0 < N) (j : Lifts e N P Q a b) : Obstruction.Kernel h :=
  Additive.ofMul (⟨j.relative h,j.central h⟩ : Layers.relativeGroup N h)

/-- The low-edge identification is transported along the two specified
positive routes to a common numbered set of delay sites. The comparison
uses a single normalizer. No assumption on sizes or on a further jet. -/
theorem matched (h : 0 < N) (p : Access E a₀ P a) (q : Access J b₀ Q b)
    {g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q} {t : N < K}
    (l : ∃ᶠ H in atTop, AtHeight E J a₀ b₀ P Q a b g t π H)
    (j : Lifts e N P Q a b) :
    comparisonValue h j = Obstruction.delta h (stationary q.start p.start) π := by
  obtain ⟨z,f⟩ := (Obstruction.read h).surjective (comparisonValue h j)
  rw [← f,← delta_read p.start q.start,← at_level h p q l j]
  exact congrArg (fun x : Obstruction.Kernel h => x.toMul.val) f.symm

theorem quotient (h : 0 < N) (p : Access E a₀ P a) (q : Access J b₀ Q b)
    (g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q) (t : N < K)
    (j : Lifts e N P Q a b) :
    (QuotientAddGroup.mk (comparisonValue h j) : Obstruction.Values h J) =
    Obstruction.omegaClass h (stationary q.start p.start) := by
  obtain ⟨π,l⟩ := p.matches q g t
  rw [matched h p q l j,Obstruction.quotient]

end WilliamsSSE.Paper.Locality
end
