import Paper.TimeStability

/-! # Largest successful index in a short range -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest
open Matrix
variable {d D h e m k l : X → ℕ} {z : X → ℤ} {V : ∀ x, PerronTest.Square (k x) ℤ}
variable {u w : X → ℕ → ℤ} {N : X → ℕ}

theorem Brief.maximum {S : X → ℕ → Prop} [∀ x, DecidablePred (S x)]
    (p : Brief Γ n) (t : Inspect Γ n S) :
    Brief Γ (fun x => ((range (n x)).filter (S x)).sup id) := by
  let U x := (range (n x)).filter (S x)
  have h (x) : (U x).sup id ≤ n x := Finset.sup_le fun i l =>
    (mem_range.mp (mem_filter.mp l).1).le
  refine ⟨p.cut h ?_,p.short.mono h⟩
  intro Y Δ v i c _
  have u : Test Δ (fun y => ∃ j<n (v y), S (v y) j ∧ i y≤j) := by
    apply (p.pull v).some_lt
    intro Z Θ w j a e
    exact (t (v.comp w) a e).and ((c.pull w).le a)
  refine (c.zero.or u).congr fun y => ?_
  by_cases b : i y=0
  · simp [b]
  change _ ↔ i y ≤ (U (v y)).sup id
  rw [Finset.le_sup_iff (show (⊥ : ℕ) < i y from Nat.pos_of_ne_zero b)]
  simp [U,b,and_assoc]

end WilliamsSSE.Paper.Fast
end
