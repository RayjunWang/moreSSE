import Paper.ForwardPivot

/-! # The two pivot costs in symbol coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forward
open Williams Williams.PositiveDelay Williams.StationaryTriangles Williams.Components
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Bridge Matrix Polynomial
open WilliamsSSE.Signed (Mat)
open Orbits Periods Transport Locality
variable {M : Type} [AddCommGroup M] [Module Z M]
  {m d n N k K : ℕ} {E : Mat m m} {J : Mat d d}
  {P Q : Matrix (Fin n) (Fin n) Z} {a b : Fin n → M} {e : Fin n ↪ ℕ}
  {a₀ : Fin m → M} {b₀ : Fin d → M} {π : Plan.Match N E J}
  {H l : ℕ} {v w : SG.Vector N}

open Finset Sorting TriangleSymbol SchurLift

theorem one_step (h : 0 < N) (R : Matrix (Fin m) (Fin d) ℤ) (S : Matrix (Fin d) (Fin m) ℤ) :
    (symbols h (Scan.total h R S)).toMul.val = finalWord N R S * (initial N R S)⁻¹ :=
  (price_formula h R S).symm

def vertexPair (h : 0 < N) (i j : ℕ) :=
  Obstruction.read h ((torus h).pair i j)

theorem vertexPair_eq (h : 0 < N) (i j : ℕ) :
    (vertexPair h i j).toMul.val = brace (zeta h i) (zeta h j) :=
  encoded h _ _ (zeta_aug h j)

theorem vertex (h : 0 < N) (A : Mat m m) :
    symbols h (Transport.endpoint h A) =
    ∑ i : Fin m, ∑ j : Fin m, if j < i then
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
        if b < a then (multiplicity N A i a * multiplicity N A j b) • vertexPair h a b else 0
      else 0 := by
  simp only [symbols,Transport.endpoint,neg_neg,crossingSum,pairSum,
    map_sum,apply_ite (Obstruction.read h),map_zero,map_nsmul,vertexPair]

end WilliamsSSE.Paper.Forward
end
