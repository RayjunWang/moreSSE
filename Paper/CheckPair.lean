import Paper.CheckOrder

/-! # The four equations and the two support tests -/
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

theorem signed_test (a : Data Γ A η) (b : Data Γ B η)
    (p : Entries Γ U) (q : Entries Γ V) (d : Can Γ k) :
    Test Γ (fun x => PositiveDelay.Signed (ints (A x)) (ints (B x)) (U x) (V x) (k x)) := by
  have f := (a.table.mul p a.order).test (p.mul b.table b.order) a.order b.order
  have g := (b.table.mul q b.order).test (q.mul a.table a.order) b.order a.order
  have e := (p.mul q b.order).test (a.table.pow d a.order) a.order a.order
  have l := (q.mul p a.order).test (b.table.pow d b.order) b.order b.order
  refine (f.and (g.and (e.and l))).congr fun _ => ?_
  exact ⟨fun ⟨w,i,j,k⟩ => ⟨w,i,j,k⟩, fun u => ⟨u.forward,u.reverse,u.first,u.second⟩⟩

theorem pair_test (a : Data Γ A η) (b : Data Γ B η) (t : Visible Γ r s) (u : Visible Γ s r)
    (p : Entries Γ U) (w : Entries Γ V) (c : Can Γ q) (d : Can Γ k) :
    Test Γ (fun x => Linear.Pair (A x) (B x) (r x) (s x) (q x) (U x) (V x) (k x)) := by
  have h := signed_test a b p w (c.mul d)
  have f := t.allowed a.order b.order p
  have g := u.allowed b.order a.order w
  exact (h.and (f.and g)).congr fun _ =>
    ⟨fun ⟨v,i,j⟩ => ⟨v,i,j⟩,fun e => ⟨e.lag,e.along,e.across⟩⟩

end WilliamsSSE.Paper.Machine
end
