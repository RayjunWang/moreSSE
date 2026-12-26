import Paper.CheckInput

/-! # Access to the order comparison across the two phase spaces -/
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

def Visible (Γ : View X) {m n : X → ℕ} {R : X → Type} [∀ x, PartialOrder (R x)]
    (r : ∀ x, Fin (m x) → R x) (s : ∀ x, Fin (n x) → R x) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, Fin (m (v y))} {j : ∀ y, Fin (n (v y))},
    Index Δ i → Index Δ j → Test Δ (fun y => r (v y) (i y) ≤ s (v y) (j y))

theorem Visible.pull (t : Visible Γ r s) (v : Query Δ Γ) :
    Visible Δ (fun y => r (v y)) (fun y => s (v y)) :=
  fun _ _ w _ _ a b => t (v.comp w) a b

theorem Visible.eq (t : Visible Γ r s) (u : Visible Γ s r) (v : Query Δ Γ)
    {i : ∀ y, Fin (m (v y))} {j : ∀ y, Fin (n (v y))} (a : Index Δ i) (b : Index Δ j) :
    Test Δ (fun y => r (v y) (i y) = s (v y) (j y)) :=
  ((t v a b).and (u v b a)).congr fun _ => le_antisymm_iff.symm

theorem Visible.allowed (t : Visible Γ r s) (a : Can Γ m) (b : Can Γ n) (p : Entries Γ U) :
    Test Γ (fun x => Allowed (r x) (s x) (U x)) := by
  unfold Allowed
  refine a.allFin ?_
  intro Y Δ v i e
  refine (b.pull v).allFin ?_
  intro Z Θ w j g
  exact (t (v.comp w) (e.pull w) g).not.imp ((p (v.comp w) (e.pull w) g).eq (.lit 0))

theorem Visible.positive (t : Visible Γ r s) (u : Visible Γ s r)
    (a : Can Γ m) (b : Can Γ n) (p : Entries Γ U) :
    Test Γ (fun x => ∀ i j, r x i=s x j → 0 < U x i j) := by
  refine a.allFin ?_
  intro Y Δ v i e
  refine (b.pull v).allFin ?_
  intro Z Θ w j g
  exact (t.eq u (v.comp w) (e.pull w) g).imp
    ((Signed.lit 0).lt (p (v.comp w) (e.pull w) g))

end WilliamsSSE.Paper.Machine
end
