import Paper.RegisterVector

/-! # Accumulating periodic observations in bounded space -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}

namespace Colors

theorem names [∀ x, Fintype (I x)] {A : ∀ x, Numbers (I x)}
    {F : ∀ x, I x → SG.Vector (N x)}
    (p : Can Γ fun x => (A x).size)
    (h : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {j : ∀ y, I (w y)},
      Named Δ (fun y => A (w y)) j → Colors Δ (fun y => F (w y) (j y))) :
    Colors Γ (fun x => ∑ j, F x j) := by
  intro Y Δ v i t
  let g (y : Y) (j : I (v y)) := (F (v y) j (i y)).val
  have b : Can Δ (fun y => ∑ j, g y j) := by
    apply Can.sumNames (A:=fun y => A (v y)) (p.pull v)
    intro Z Θ w j s
    exact (h (v.comp w) s).get (t.pull w)
  refine (b.mod (t.can.add (.lit 1))).congr fun y => ?_
  simp only [g,Finset.sum_apply,val_sum]

theorem sumFin {F : ∀ x, Fin (m x) → SG.Vector (N x)} (p : Can Γ m)
    (h : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {j : ∀ y, Fin (m (w y))},
      Index Δ j → Colors Δ (fun y => F (w y) (j y))) :
    Colors Γ (fun x => ∑ j, F x j) := by
  refine names (A:=fun x => Numbers.fin (m x)) p ?_
  intro Y Δ w j s
  exact h w s

theorem sumRange {F : ∀ x, ℕ → SG.Vector (N x)} (p : Can Γ m)
    (h : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {j : Y → ℕ},
      Can Δ j → (∀ y, j y < m (w y)) → Colors Δ (fun y => F (w y) (j y))) :
    Colors Γ (fun x => ∑ j ∈ range (m x), F x j) := by
  refine (sumFin (F:=fun x j => F x j.val) p ?_).congr fun x =>
    Fin.sum_univ_eq_sum_range (F x) (m x)
  intro Y Δ w j s
  exact h w s.can (fun _ => Fin.isLt _)

theorem eq (r : Can Γ N) (p : Colors Γ F) (q : Colors Γ H) :
    Test Γ fun x => F x=H x := by
  apply (r.allFin (S:=fun x i => (F x i).val=(H x i).val) ?_).congr
  · exact fun _ => ⟨fun e => funext fun i => Fin.ext (e i),fun e _ => by rw [e]⟩
  intro Y Δ w i t
  exact (p w t).eq (q w t)

end Colors

end WilliamsSSE.Paper.Machine
end
