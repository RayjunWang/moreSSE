import Paper.SmallFront

/-! # The same first-return sequence in both orientations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}

def reversed (h : ∀ n, m < n → G n = 0) : Expansion G :=
  let T := expansion (m:=m) (G:=fun n => (G n)ᵀ) (fun n e => by rw [h n e,transpose_zero])
  { R := T.R
    C := T.Bᵀ
    B := T.Cᵀ
    N := T.Nᵀ
    nil := by
      obtain ⟨n,a⟩ := T.nil
      exact ⟨n,by rw [← transpose_pow,a,transpose_zero]⟩
    coeff := by
      intro n
      have t := congrArg Matrix.transpose (T.coeff n)
      simpa only [transpose_transpose,transpose_mul,transpose_pow,Matrix.mul_assoc] using t }

theorem displayed (h : ∀ n, m < n → G n = 0) :
    (reversed h).graph = (front m G).submatrix (deck m I) (deck m I) := by
  have b := congrArg Matrix.transpose (deck_graph (m:=m) (G:=fun n => (G n)ᵀ)
    (fun n e => by rw [h n e,transpose_zero]))
  rw [Expansion.graph,fromBlocks_transpose,transpose_transpose] at b
  exact b

theorem relay (s : ∀ n, m < n → G n = 0) (y : Expansion G) :
    Subdivision.SSE (front m G) y.graph := by
  have l := reorder (deck m I) (front m G)
  rw [← displayed s] at l
  exact l.join ((reversed s).same y)

theorem enlarge {P : Matrix I I Z} {H : ℕ} (r : Phase.Rail.Reads G P)
    (s : ∀ n, m < n → G n = 0) (h : Delay.Fits H P)
    (o : Fin k ≃ Delay.Site H I) :
    ∃ A : Signed.Mat k k, Subdivision.SSE (front m G) A ∧
      ints A = (Delay.companion H P).submatrix o o := by
  have e := r.small h
  let y := Phase.Rail.station e
  let g := (Phase.Rail.space H I).symm
  exact ⟨_,((relay s y).join (reorder g y.graph)).join
    (reorder o (y.graph.submatrix g g)),congrArg (fun A => A.submatrix o o)
      (Phase.Rail.home_graph r e)⟩

end WilliamsSSE.Paper.SmallGraphs
end

