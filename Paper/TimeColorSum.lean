import Paper.TimeColors

/-! # Polynomially many cyclic-coordinate sums and the standard generators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}


namespace Colors

theorem sumFin {F : ∀ x, Fin (m x) → SG.Vector (N x)} (p : Brief Γ m)
    (h : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {j : ∀ y, Fin (m (w y))},
      Index Δ j → Colors Δ (fun y => F (w y) (j y))) :
    Colors Γ (fun x => ∑ j, F x j) := by
  intro Y Δ v i t
  let g (y : Y) (j : Fin (m (v y))) := (F (v y) j (i y)).val
  have b : Can Δ (fun y => ∑ j, g y j) := by
    apply Brief.sumFin (u:=g) (p.pull v)
    intro Z Θ w j s
    exact (h (v.comp w) s).get (t.pull w)
  refine (b.mod (t.can.add (.lit 1))).congr fun y => ?_
  simp only [g,Finset.sum_apply,Machine.Colors.val_sum]

theorem sumRange {F : ∀ x, ℕ → SG.Vector (N x)} (p : Brief Γ m)
    (h : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {j : Y → ℕ},
      Can Δ j → (∀ y, j y < m (w y)) → Colors Δ (fun y => F (w y) (j y))) :
    Colors Γ (fun x => ∑ j ∈ range (m x), F x j) := by
  refine (sumFin (F:=fun x j => F x j.val) p ?_).congr fun x =>
    Fin.sum_univ_eq_sum_range (F x) (m x)
  intro Y Δ w j s
  exact h w s.can (fun _ => Fin.isLt _)

theorem eq (r : Brief Γ N) (p : Colors Γ F) (q : Colors Γ H) :
    Test Γ fun x => F x=H x := by
  apply (r.allFin (S:=fun x i => (F x i).val=(H x i).val) ?_).congr
  · exact fun _ => ⟨fun e => funext fun i => Fin.ext (e i),fun e _ => by rw [e]⟩
  intro Y Δ w i t
  exact (p w t).eq (q w t)

end Colors

variable [∀ x, NeZero (d x)]
open Machine (rotation_val twiceAt)

theorem Colors.rotation {i : ∀ x, Fin (d x)} (p : Can Γ d) (s : Index Γ i) :
    Colors Γ (fun x => SG.rotation (N x) (d x) (i x)) := by
  intro Y Δ v j t
  refine (((p.pull v).eq (t.can.add (.lit 1))).ite (s.can.pull v) (.lit 0)).congr fun y => ?_
  exact (rotation_val ..).symm

theorem Colors.sign (p : Brief Γ N) (q : Can Γ d) :
    Colors Γ (fun x => SG.sign (N x) (d x)) := by
  refine (Colors.sumRange (F:=fun x i =>
    SG.rotation (N x) (twiceAt (d x) i) (Orbits.half _)) p ?_).congr
    fun _ => (Machine.sign_sum ..).symm
  intro Y Δ v i k t
  have b := (q.pull v).mul ((Can.lit 2).pow k ((p.short.pull v).mono fun y => (t y).le))
  have w : Can Δ (fun y => twiceAt (d (v y)) (i y)) := b.add b
  exact Colors.rotation (i:=fun _ => Orbits.half _) w (w.div (.lit 2))

end WilliamsSSE.Paper.Fast
end
