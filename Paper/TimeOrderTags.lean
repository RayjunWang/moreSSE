import Paper.TimeOrderMatrix

/-! # Restricting by computed labels and propagating them through a rectangle -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams Williams.PositiveDelay
open Recognize (labels)
namespace Reduction
variable {I J K : X → Type} [∀ x, Fintype (I x)] [∀ x, LinearOrder (I x)]
  [∀ x, Fintype (J x)] [∀ x, LinearOrder (J x)] [∀ x, Fintype (K x)] [∀ x, LinearOrder (K x)]
  {i j : ∀ x, I x} {o : ∀ x, J x} {P : ∀ x, I x → Prop}
variable {m k l : X → ℕ} {A : ∀ x, Matrix (I x) (I x) ℕ}
  {B : ∀ x, Matrix (J x) (J x) ℕ} {U T : ∀ x, Matrix (I x) (J x) ℤ}
  {F : ∀ x, Matrix (I x) (I x) ℤ} {V : ∀ x, Matrix (J x) (K x) ℤ}
open Williams.Components (Cell block advance)
open Prescription (early transfer)
variable {g : ∀ x, I x → ℕ} {h : ∀ x, J x → ℕ}

def Tags (Γ : View X) {I : X → Type} [∀ x, Fintype (I x)] [∀ x, LinearOrder (I x)]
    (g : ∀ x, I x → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, I (v y)},
    Vertex Δ i → Can Δ (fun y => g (v y) (i y))

theorem Tags.pull (p : Tags Γ g) (v : Query Δ Γ) : Tags Δ fun y => g (v y) := by
  intro Z Θ w i a
  exact p (v.comp w) a

theorem Tags.cell (p : Tags Γ g) (a : Can Γ n) :
    Probe Γ (fun x i => g x i = n x) := by
  intro Y Δ v i t
  exact (p v t).eq (a.pull v)

theorem Access.restrict {Q : ∀ x, J x → Prop}
    [∀ x, DecidablePred (P x)] [∀ x, DecidablePred (Q x)]
    (p : Access Γ U) (a : OrderSize Γ I) (b : OrderSize Γ J) (s : Probe Γ P) (t : Probe Γ Q) :
    Access Γ (fun x => (U x).submatrix (Subtype.val : Subtype (P x) → I x)
      (Subtype.val : Subtype (Q x) → J x)) := by
  intro Y Δ v i j r q
  exact p v (r.val (a.pull v) (s.pull v)) (q.val (b.pull v) (t.pull v))

theorem Access.early (p : Access Γ fun x => ints (A x)) (q : Access Γ U)
    (a : OrderSize Γ I) : Access Γ (fun x => early (A x) (U x)) :=
  (p.pow a.brief a).mul q a

theorem Tags.transfer (s : Tags Γ g) (p : Access Γ fun x => ints (A x)) (q : Access Γ U)
    (a : OrderSize Γ I) : Tags Γ fun x => transfer (A x) (g x) (U x) := by
  have t := p.early q a
  intro Y Δ v j u
  unfold Prescription.transfer advance
  apply (a.pull v).sup
  intro Z Θ w i c
  exact ((t (v.comp w) c (u.pull w)).abs.eq (.lit 0)).not.ite (s (v.comp w) c) (.lit 0)

end Reduction

end WilliamsSSE.Paper.Fast
end
