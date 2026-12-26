import Paper.TimeBinarySearch
import Paper.AlgorithmInput

/-! # Computing the input bit bounds, including zero-order matrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Matrix Williams.PositiveDelay
variable {m : X → ℕ} {s : ∀ x, Fin (n x) → ℕ}

theorem Brief.supShort (p : Brief Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, Fin (n (v y))},
      Index Δ i → Brief Δ (fun y => s (v y) (i y))) :
    Brief Γ (fun x => univ.sup (s x)) := by
  obtain ⟨P,k⟩ := (h (origin p.can) (Query.slot p.can)).short
  refine ⟨p.supValues (s:=s) ?_,⟨P,fun x => Finset.sup_le (fun i _ => k ⟨x,i⟩)⟩⟩
  intro Y Δ v i c
  exact (h v c).can

theorem Entries.bitBound {A : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
    (p : Entries Γ A) (r : Brief Γ m) (t : Brief Γ n) :
    Brief Γ fun x => IntegerAlgorithm.bitBound (A x) := by
  unfold IntegerAlgorithm.bitBound
  apply r.supShort
  intro Y Δ v i c
  apply (t.pull v).supShort
  intro Z Θ w j b
  exact (p (v.comp w) (c.pull w) b).abs.digits

theorem Values.bitBound {u : ∀ x, Fin (n x) → ℤ} (p : Values Γ u) (t : Brief Γ n) :
    Brief Γ fun x => IntegerAlgorithm.bitBound (of fun i (_ : Fin 1) => u x i) := by
  have z : Entries Γ fun x => (of fun i (_ : Fin 1) => u x i) := by
    intro Y Δ v i j c _
    exact p v c
  exact z.bitBound t (.lit 1)

end WilliamsSSE.Paper.Fast
end
