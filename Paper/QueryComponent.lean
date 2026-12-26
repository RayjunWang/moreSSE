import Paper.QueryIrred

/-! # Checking a single communicating class on an arbitrary query -/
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
open Prescription (Admissible early transfer)

theorem component_test (v : PrimitiveTest) (y : Can Γ Γ.size)
    (a : Data Γ A η) (b : Data Γ B η) (u : Entries Γ U)
    (ra : ∀ x, Components.Recurrent (A x)) (rb : ∀ x, Components.Recurrent (B x))
    (z : Index Γ i) (w : ∀ x, Admissible (A x) (B x) (U x)) :
    Test Γ fun x =>
      let g := PositiveDelay.levelNo (A x)
      let h := transfer (A x) g (U x)
      let k := g (i x)
      Linear.Lifts (block g k k (A x)) (block h k k (B x)) (part g h k (early (A x) (U x))) := by
  let l := fun x => levelNo (A x) (i x)
  have g := a.levelNo
  have s := g.transfer a u
  have k : Can Γ l := g.get z
  let e := fun x => numbering (levelNo (A x)) (l x)
  let f := fun x => numbering (transfer (A x) (levelNo (A x)) (U x)) (l x)
  have j (x : X) := (component_queries (w x) (ra x) (rb x)).1 (l x)
  have j' (x : X) := (j x).2.2.2.rename (e x) (f x)
  have pos (x : X) : 0 < Fintype.card (Components.Cell (levelNo (A x)) (l x)) :=
    Fintype.card_pos_iff.mpr ⟨⟨i x,rfl⟩⟩
  have m := irreducible_test v y (a.block g k) (b.block s k)
    ((a.early u).part a.order b.order k g s)
    (fun x => Corners.rec_change (j x).1 (e x))
    (fun x => Corners.rec_change (j x).2.1 (f x))
    (fun x => Corners.comm_change (j x).2.2.1 (e x))
    (i:=fun x => ⟨0,pos x⟩) (Can.lit 0) (fun x => (j' x).1)
  exact m.congr fun x => (j' x).2

theorem prescribed_of_primitive (v : PrimitiveTest) : Prescribed := by
  intro X Γ m n η A B U y a b u ra rb w
  refine Test.congr (Q:=fun x => Linear.Lifts (A x) (B x) (U x)) ?_
    (fun x => (component_queries (w x) (ra x) (rb x)).2)
  refine a.order.allFin ?_
  intro Y Δ z i t
  exact component_test v ((y.pull z).congr z.same) (a.pull z) (b.pull z) (u.pull z)
    (fun _ => ra _) (fun _ => rb _) t (fun _ => w _)

end WilliamsSSE.Paper.Machine
end
