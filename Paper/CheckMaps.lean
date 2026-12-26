import Paper.CheckLift
import Paper.RegisterChoose

/-! # Quantifying over all matching functions, including empty domains -/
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

theorem Can.existsMaps {S : ∀ x, (Fin (n x) → Fin (m x)) → Prop}
    (p : Can Γ n) (t : Short Γ n) (q : Can Γ m)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, Fin (n (v y)) → Fin (m (v y))},
      PositionsOf Δ i → Test Δ (fun y => S (v y) (i y))) :
    Test Γ (fun x => ∃ i, S x i) := by
  let a := fun x => Numbers.fin (n x)
  let b := fun x => Numbers.fin (m x)
  refine Can.existsNames (A:=fun x => (a x).maps (b x)) (q.power p t) ?_
  intro Y Δ v i u
  refine h v ?_
  intro Z Θ w j g
  exact (u.pull w).call (t.pull (v.comp w)) (q.pull (v.comp w)) g

theorem Visible.before {v : ∀ x, Fin (l x) → Fin (m x)}
    (h : Visible Γ r s) (p : PositionsOf Γ v) :
    Visible Γ (fun x => r x ∘ v x) s :=
  fun _ _ w _ _ e g => h w (p w e) g

theorem Visible.after {v : ∀ x, Fin (l x) → Fin (n x)}
    (h : Visible Γ r s) (p : PositionsOf Γ v) :
    Visible Γ r (fun x => s x ∘ v x) :=
  fun _ _ w _ _ e g => h w e (p w g)

theorem frame_visible (a : Data Γ A η) (t : Can Γ q)
    (h : ∀ x, Linear.Frame (A x) (r x) (q x)) : Visible Γ r r := by
  intro Y Δ v i j e f
  refine ((Signed.lit 0).lt ((a.table.pow t a.order) v e f)).congr fun y => ?_
  exact ⟨fun g => by by_contra w; exact g.ne' ((h _).fills.supp _ _ w),fun g => (h _).fills.pos _ _ g⟩

end WilliamsSSE.Paper.Machine
end
