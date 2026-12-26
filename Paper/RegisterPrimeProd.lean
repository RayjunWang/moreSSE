import Paper.RegisterPrimeSum

/-! # Products over primes below a known bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset MinorWeights
variable {d m p e : X → ℕ} {z : X → ℤ}

theorem Read.primeProd {f : X → ℕ → ℕ} (r : Read Γ m) (v : Can Γ d)
    (t : ∀ x, Supported (m x) (d x))
    (h : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {p : Y → ℕ},
      Can Δ p → (∀ y, p y ∈ (m (w y)).primeFactors) → Read Δ (fun y => f (w y) (p y))) :
    Read Γ fun x => ∏ i ∈ (m x).primeFactors, f x i := by
  let g (x : X) (i : ℕ) := if i ∈ (m x).primeFactors then f x i else 1
  have e : Stream Γ (fun x => d x+1) g := by
    intro Y Δ w i k _
    apply Test.read_branch ((r.pull w).primeFactor k)
    · let b := Query.incl Δ fun y => i y ∈ (m (w y)).primeFactors
      refine (h (w.comp b) (k.pull b) (fun y => y.property)).congr fun y => ?_
      unfold g; rw [if_pos y.property];rfl
    · exact (Read.lit 1).congr fun y => by unfold g;rw [if_neg y.property]
  refine (e.product (v.add (.lit 1))).congr fun x => ?_
  have w : (m x).primeFactors ⊆ range (d x+1) :=
    fun i l => mem_range.mpr (Nat.lt_succ_of_le (t x i l))
  rw [← prod_subset w (fun i _ j => show g x i=1 by unfold g;rw [if_neg j])]
  exact prod_congr rfl fun i j => if_pos j

end WilliamsSSE.Paper.Machine
end
