import Paper.CheckMaps

/-! # Verifying a relabeling of the target phase space -/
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
variable {R : X → Type} [∀ x, PartialOrder (R x)]
  {r : ∀ x, Fin (m x) → R x} {s : ∀ x, Fin (n x) → R x}

theorem Visible.filled (h : Visible Γ r s) (a : Can Γ m) (b : Can Γ n) (p : Entries Γ U) :
    Test Γ fun x => Filled (r x) (s x) (U x) := by
  have t : Test Γ fun x => ∀ i j, r x i ≤ s x j → 0 < U x i j := by
    refine a.allFin ?_
    intro Y Δ v i e
    refine (b.pull v).allFin ?_
    intro Z Θ w j g
    exact (h (v.comp w) (e.pull w) g).imp
      ((Signed.lit 0).lt (p (v.comp w) (e.pull w) g))
  exact ((h.allowed a b p).and t).congr fun _ =>
    ⟨fun z => ⟨z.1,z.2⟩,fun z => ⟨z.supp,z.pos⟩⟩

theorem Visible.surjective (h : Visible Γ r s) (g : Visible Γ s r)
    (a : Can Γ m) (b : Can Γ n) (y : ∀ x, Function.Surjective (r x)) :
    Test Γ fun x => Function.Surjective (s x) := by
  have t : Test Γ fun x => ∀ i, ∃ j, s x j = r x i := by
    refine a.allFin ?_
    intro Y Δ v i e
    refine (b.pull v).existsFin ?_
    intro Z Θ w j z
    exact g.eq h (v.comp w) z (e.pull w)
  refine t.congr fun x => ⟨fun p t => ?_,fun p _ => p _⟩
  obtain ⟨i,rfl⟩ := y x t
  exact p i

theorem target (a : Data Γ A η) (b : Data Γ B η) (c : Can Γ q)
    (h : ∀ x, Linear.Frame (A x) (r x) (q x)) {w : ∀ x, Fin (n x) → Fin (m x)}
    (p : PositionsOf Γ w) :
    Test Γ fun x => Linear.Frame (B x) (r x ∘ w x) (q x) := by
  have u := frame_visible a c h
  have t := (u.after p).surjective (u.before p) a.order b.order (fun x => (h x).onto)
  have v := ((u.before p).after p).filled b.order b.order (b.table.pow c b.order)
  exact (t.and v).congr fun _ =>
    ⟨fun z => ⟨z.1,z.2⟩,fun z => ⟨z.onto,z.fills⟩⟩

end WilliamsSSE.Paper.Machine
end
