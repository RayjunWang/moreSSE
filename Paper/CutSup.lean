import Paper.CutBlock

/-! # Finding the maximum of accessible finite data -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
variable {m l k q u η : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}
open Finset
open Williams.Components hiding Allowed Recurrent Phases
variable {i j : ∀ x, Fin (m x)}
  {g : ∀ x, Fin (m x) → ℕ} {h : ∀ x, Fin (n x) → ℕ}

theorem Values.sup (v : Values Γ g) (p : Can Γ m) :
    Can Γ fun x => Finset.univ.sup (g x) := by
  have a := p.sumFin (u:=g) (fun w _ t => v w t)
  refine (a.add (.lit 1)).least (S:=fun x i => ∀ j, g x j ≤ i) ?_ ?_ ?_ ?_
  · intro Y Δ w i t _
    refine (p.pull w).allFin ?_
    intro Z Θ r j e
    exact (v (w.comp r) e).le (t.pull r)
  · intro x
    exact Nat.lt_succ_of_le (Finset.sup_le fun i h =>
      single_le_sum (f:=g x) (fun _ _ => Nat.zero_le _) h)
  · exact fun _ j => Finset.le_sup (f:=g _) (mem_univ j)
  · exact fun _ _ h => Finset.sup_le fun j _ => h j

theorem Can.maxRange {P : X → ℕ → Prop} [∀ x, DecidablePred (P x)]
    (a : Can Γ m) (h : Inspect Γ m P) :
    Can Γ fun x => ((range (m x)).filter (P x)).sup id := by
  refine (a.add (.lit 1)).least (S:=fun x i => ∀ j < m x, P x j → j ≤ i) ?_ ?_ ?_ ?_
  · intro Y Δ v i t _
    refine (a.pull v).all_lt ?_
    intro Z Θ w j r z
    exact (h (v.comp w) r z).imp (r.le (t.pull w))
  · exact fun _ => Nat.lt_succ_of_le (Finset.sup_le fun j t =>
      (mem_range.mp (mem_filter.mp t).1).le)
  · intro x i z u
    exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr z,u⟩)
  · intro x i z
    exact Finset.sup_le fun j u => z j (mem_range.mp (mem_filter.mp u).1) (mem_filter.mp u).2

end WilliamsSSE.Paper.Machine
end
