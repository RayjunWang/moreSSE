import Paper.TimeIndices

/-! # An encoding of the current bordered minor -/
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

def positions {k m : ℕ} (u : Fin k → Fin m) := encode (fun i => (u i).val) 0

def panel {m n : ℕ} (p : Panel m n) :=
  Nat.pair p.k (Nat.pair (positions p.rows) (positions p.cols))

structure Available (Γ : View X) {m n : X → ℕ} (p : ∀ x, Panel (m x) (n x)) : Prop where
  length : Brief Γ (fun x => (p x).k)
  rows : Indices Γ (fun x => (p x).rows)
  cols : Indices Γ (fun x => (p x).cols)

theorem Indices.store {u : ∀ x, Fin (k x) → Fin (m x)} (h : Indices Γ u) (r : Brief Γ k) :
    Can Γ (fun x => positions (u x)) := by
  apply r.encode (Can.lit 0)
  intro Y Δ v j t
  exact (h v t).can

theorem Available.store (h : Available Γ p) : Can Γ fun x => panel (p x) :=
  h.length.can.pair ((h.rows.store h.length).pair (h.cols.store h.length))

theorem Available.load (t : Short Γ fun x => (p x).k) (s : Can Γ fun x => panel (p x)) :
    Available Γ p := by
  have w : Brief Γ (fun x => (p x).k) :=
    ⟨s.left.congr (fun _ => congrArg Prod.fst (Nat.unpair_pair ..)),t⟩
  have q : Can Γ (fun x => Nat.pair (positions (p x).rows) (positions (p x).cols)) :=
    s.right.congr (fun _ => congrArg Prod.snd (Nat.unpair_pair ..))
  have a : Can Γ (fun x => positions (p x).rows) :=
    q.left.congr (fun _ => congrArg Prod.fst (Nat.unpair_pair ..))
  have b : Can Γ (fun x => positions (p x).cols) :=
    q.right.congr (fun _ => congrArg Prod.snd (Nat.unpair_pair ..))
  refine ⟨w,?_,?_⟩
  · intro Y Δ v j r
    exact (a.pull v).field (w.pull v) r
  intro Y Δ v j r
  exact (b.pull v).field (w.pull v) r

end WilliamsSSE.Paper.Fast
end
