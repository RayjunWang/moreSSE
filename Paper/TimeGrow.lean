import Paper.TimePanel

/-! # Bordering and querying the current minor -/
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

theorem Available.empty (Γ : View X) (m n : X → ℕ) :
    Available Γ (fun x => Panel.empty (m x) (n x)) :=
  ⟨.lit 0,.nil,.nil⟩

theorem Available.pull (w : Available Γ p) (v : Query Δ Γ) :
    Available Δ (fun y => p (v y)) :=
  ⟨w.length.pull v,w.rows.pull v,w.cols.pull v⟩

theorem Available.grow (w : Available Γ p) {i : ∀ x, Fin (m x)} {j : ∀ x, Fin (n x)}
    (r : Index Γ i) (s : Index Γ j) : Available Γ fun x => (p x).grow (i x,j x) :=
  ⟨w.length.add (.lit 1),w.rows.append w.length r,w.cols.append w.length s⟩

theorem Available.block (w : Available Γ p) (u : Entries Γ A) :
    Entries Γ fun x => (p x).block (A x) := by
  intro Y Δ v i j r s
  exact u v (w.rows v r) (w.cols v s)

theorem panel_bound (t : Tiny a (fun x => (p x).k)) (r : Tiny a m) (s : Tiny a n) :
    Small a (fun x => panel (p x)) := by
  have h : Small a (fun x => positions (p x).rows) :=
    small_encode (u:=fun x i => ((p x).rows i).val) t r.small (.const 0)
      (fun x i => ((p x).rows i).isLt.le)
  have g : Small a (fun x => positions (p x).cols) :=
    small_encode (u:=fun x i => ((p x).cols i).val) t s.small (.const 0)
      (fun x i => ((p x).cols i).isLt.le)
  exact t.small.pair (h.pair g)

end WilliamsSSE.Paper.Fast
end
