import Paper.FactorExpand
import Paper.FactorPrimitive

/-! # Companions with target-indexed remaining delays -/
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

def front (m : ℕ) (G : ℕ → Matrix I I K) : Matrix (Deck m I) (Deck m I) K :=
  (compact m (fun i => (G i)ᵀ))ᵀ

omit [Fintype I] in
theorem home (G : ℕ → Matrix I I K) (i : Fin (m+1)) (l j : I) :
    front m G (0,l) (i,j) = G i.val l j := compact_home (fun n => (G n)ᵀ) i j l

omit [Fintype I] in
theorem next_level (G : ℕ → Matrix I I K) (i : Fin (m+1)) (l j : I) (t : Fin m) :
    front m G (t.succ,l) (i,j) =
      if i = t.castSucc ∧ j = l then 1 else 0 := compact_next (fun n => (G n)ᵀ) i j l t

omit [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq I] in
theorem diagonal_transpose (m : ℕ) (D : Matrix I J K) :
    (repeatBlock m Dᵀ)ᵀ = repeatBlock m D := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp only [transpose_apply,repeatBlock,of_apply,eq_comm]

theorem intertwine {G : ℕ → Matrix I I K} {H : ℕ → Matrix J J K} (m : ℕ) {D : Matrix I J K}
    (e : ∀ n, D * H n = G n * D) :
    repeatBlock m D * front m H = front m G * repeatBlock m D := by
  have b (n : ℕ) : Dᵀ * (G n)ᵀ = (H n)ᵀ * Dᵀ := by
    rw [← transpose_mul,← e,transpose_mul]
  simpa only [transpose_mul,diagonal_transpose,front] using congrArg Matrix.transpose (commute m b).symm

omit [Fintype I] in
theorem integral (m : ℕ) (G : ℕ → Matrix I I ℕ) :
    ints (front m G) = front m (fun n => ints (G n)) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  cases i using Fin.cases with
  | zero => simp only [ints_apply,home]
  | succ i => simp [ints_apply,next_level]

theorem vanishes {P : Matrix (Fin 2) (Fin 2) Z}
    (h : Delay.Fits (m+1) P) (u : P.det=1) :
    front m (fun n => -Elementary.layer P (n+1)) ^ (2*(m+1)) = 0 := by
  have a (n : ℕ) : Elementary.layer Pᵀ n = (Elementary.layer P n)ᵀ := rfl
  have t : Delay.Fits (m+1) Pᵀ :=
    ⟨by rw [a,h.1,transpose_one],fun n l => by rw [a,h.2 n l,transpose_zero]⟩
  obtain ⟨k,b⟩ := nil_exists (G:=fun n => (-Elementary.layer P (n+1))ᵀ)
    t (fun n => by rw [a,transpose_neg]) (by rwa [det_transpose])
  unfold front
  rw [← transpose_pow]
  simpa [Deck,Nat.mul_comm] using congrArg Matrix.transpose (nil_bound b)

end WilliamsSSE.Paper.SmallGraphs
end

