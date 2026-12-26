import Paper.TagEnumeration
import Paper.Names

/-! # Reading a prescribed equivariant map back from the named vertices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.PositiveDelay Bridge Phase
open Signed (Mat)
open Orbits Periods Equiv Finset
open scoped Fin.CommRing Fin.NatCast
variable {I : Type} {m N : ℕ}
  {A : Mat m m} {L : I → Z} {z : Z}
open Detection
variable {δ ε : I → ℕ} {σ τ : Perm I} {u v : Self N A}

variable {R : Type} {G : Matrix (Option I ⊕ R) (Option I ⊕ R) ℕ}
    {e : Fin m ≃ Option I ⊕ R}

theorem Tags.reduce (a : Tags N A L) (h : a.Describes δ σ u) :
    a.Describes (Phase.bound L δ) σ u := by
  intro i t
  have p : (Phase.bound L δ (a.mark i t) : Fin (i.val+1)) = (δ (a.mark i t) : Fin (i.val+1)) := by
    apply Fin.ext
    rw [Fin.val_natCast,Fin.val_natCast,Phase.bound,a.power,
      Polynomial.natDegree_X_pow,Nat.mod_mod]
  rw [p]
  exact h i t

theorem undo_move {X : Type} {d : ℕ} [NeZero d] (w : Wheel d X)
    {x y : X} {i : Fin d} (e : w.move x i = w.move y i) : x = y := by
  have h := congrArg (fun v => w.move v (-i)) e
  simp only [w.add,add_neg_cancel,w.start] at h
  exact h

open Williams.Rounding.Hub Williams.Subdivision
variable {H : ℕ → Matrix (Option I) (Option I) ℕ} {b : Expansion H}
  {α : Fin m ≃ Option I ⊕ b.R}

theorem response {a : Tags N (number b.graph α) L} (l : Located α a)
    {p : Self N (number b.graph α)} (d : a.Describes δ σ p)
    {u : Moves (number b.graph α) (number b.graph α)}
    (h : Carries N (series ∘ L) δ σ.symm b b α α u) : inspect N u = p := by
  funext i
  apply on_reps (a.point i) (a.origin i)
  intro t
  obtain ⟨x,a₁,a₂⟩ := h (i.val+1) i.isLt (a.mark i t)
    (by rw [Function.comp_apply,a.power,map_pow,series_X])
  obtain ⟨j,w⟩ := d i t
  rw [l i t x a₁,j] at a₂
  refine undo_move (W _ i) (i := (δ (a.mark i t) : Fin (i.val+1))) ?_
  rw [w]
  apply l
  rw [first_site]
  exact a₂

end WilliamsSSE.Paper.Decoration
end
