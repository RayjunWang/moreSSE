import Paper.TimeFirst

/-! # Reading a growing sequence of row or column indices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Matrix
open Pivot (Panel)
open Machine.Binary (encode)
variable {m k : X → ℕ} {A : ∀ x, Pivot.Z (m x) (n x)}
  {p : ∀ x, Panel (m x) (n x)}

variable {u : ∀ x, Fin (k x) → Fin (m x)} {i : ∀ x, Fin (m x)}

def Indices (Γ : View X) {k m : X → ℕ} (u : ∀ x, Fin (k x) → Fin (m x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {j : ∀ y, Fin (k (v y))},
    Index Δ j → Index Δ (fun y => u (v y) (j y))

theorem Indices.pull (h : Indices Γ u) (v : Query Δ Γ) :
    Indices Δ (fun y => u (v y)) := by
  intro Z Θ w j t
  exact h (v.comp w) t

theorem Indices.nil : Indices Γ (k:=fun _ => 0) (m:=m) (fun _ => Fin.elim0) := by
  intro Y Δ v i t
  exact (Can.lit 0).congr fun y => Fin.elim0 (i y)

theorem Indices.append (h : Indices Γ u) (r : Brief Γ k) (w : Index Γ i) :
    Indices Γ (fun x => Pivot.append (u x) (i x)) := by
  intro Y Δ v j t
  unfold Index
  apply (t.can.lt (r.can.pull v)).branch
  · let d := Query.incl Δ fun y => (j y).val < k (v y)
    let a y : Fin (k (v (d y))) := ⟨(j (d y)).val,y.property⟩
    refine (h (v.comp d) (j:=a) (t.can.pull d)).can.congr fun y => ?_
    have e : j (d y) = (a y).castSucc := Fin.ext rfl
    change _ = (Pivot.append (u (v (d y))) (i (v (d y))) (j (d y))).val
    rw [e]
    simp [Pivot.append,Query.comp]
  let d := Query.incl Δ fun y => ¬(j y).val < k (v y)
  refine (w.can.pull (v.comp d)).congr fun y => ?_
  have a : ¬ (j (d y)).val < k (v (d y)) := y.property
  have e : j (d y) = Fin.last (k (v (d y))) := by
    apply Fin.ext
    rw [Fin.val_last]
    have b : (j (d y)).val < k (v (d y))+1 := (j (d y)).isLt
    omega
  change _ = (Pivot.append (u (v (d y))) (i (v (d y))) (j (d y))).val
  rw [e]
  simp [Pivot.append,Query.comp]

end WilliamsSSE.Paper.Fast
end
