import Paper.SmallSplit

/-! # Reduction of the unmodified graph to the scalar companion -/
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
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}

theorem orient (z : ∀ n, m < n → p (n+1)=0) :
    Subdivision.SSE (scalar m p) (Renewal.graph m p) := by
  have l (n : ℕ) (t : m < n) : single p n=0 := by ext i j; exact z n t
  have a := relay l (expansion l)
  have b := reorder (deck m Unit) (compact m (single p))
  rw [← deck_graph l] at b
  have c := reorder (once m) (compact m (single p))
  rw [column] at c
  exact (single_sse m p).rev.join (a.join (b.rev.join c))

theorem balance (z : ∀ n, m < n → S n=0)
    (b : ∀ n i j, S n i j = S n (.inr ()) j)
    (t : ∀ n, ∑ j, S n (.inr ()) j = p (n+1)) :
    Subdivision.SSE (front m S) (scalar m p) := by
  let R : Matrix Slot Unit ℕ := Matrix.of fun _ _ => 1
  let B : ℕ → Matrix Unit Slot ℕ := fun n => Matrix.of fun _ => S n (.inr ())
  have w (n : ℕ) (l : m < n) : B n = 0 := by ext i j; simp [B,z n l]
  have a : (fun n => R * B n) = S := by
    funext n
    ext i j
    simpa [R,B,Matrix.mul_apply] using (b n i j).symm
  have c : (fun n => B n * R) = single p := by
    funext n
    ext i j
    simpa [R,B,single,Matrix.mul_apply] using t n
  have h := split_list w R
  rw [a,c] at h
  exact h.join (single_sse m p)

theorem scalar_count (z : ∀ n, m < n → p (n+1)=0) (d : ℕ) [NeZero d] :
    Periods.count d (scalar m p) = Periods.count d (Renewal.graph m p) := by
  obtain ⟨_,r⟩ := word_of_sse (orient z)
  obtain ⟨_,_,h,_⟩ := Actions.inverse_word r
  exact Streams.equal_count h d

end WilliamsSSE.Paper.SmallGraphs
end

