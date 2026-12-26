import Paper.RegisterRecord

/-! # Indexing both halves of a periodic pattern -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}
open Williams.StationaryTriangles WilliamsSSE.LocalTest Counting
variable {P : ∀ x, Rect (m x) (n x)} {Q : ∀ x, Rect (n x) (m x)}
variable {z : ∀ x, Records (N x) (m x) (n x) (d x)}

def two (d : ℕ) := (Numbers.fin d).sum (Numbers.fin d)

def codes (N m n d : ℕ) := (two d).maps (record N m n)

theorem Index.inl {i : ∀ x, Fin (d x)} (h : Index Γ i) :
    Named Γ (fun x => two (d x)) (fun x => Sum.inl (i x)) := h

theorem Index.inr {i : ∀ x, Fin (d x)} (h : Index Γ i) (s : Can Γ d) :
    Named Γ (fun x => two (d x)) (fun x => Sum.inr (i x)) := s.add h.can

theorem Named.piece (q : Named Γ (fun x => codes (N x) (m x) (n x) (d x)) z)
    (s : Can Γ m) (t : Can Γ n) (p : Can Γ N) (r : Short Γ N) (l : Short Γ d)
    {i : ∀ x, Fin (d x) ⊕ Fin (d x)} (b : Named Γ (fun x => two (d x)) i) :
    Fields Γ fun x => z x (i x) := by
  unfold codes at q
  exact (q.call (l.add l) (s.records t p r) b).fields s t p r

theorem Named.validRows (q : Named Γ (fun x => codes (N x) (m x) (n x) (d x)) z)
    (s : Can Γ m) (t : Can Γ n) (p : Can Γ N) (r : Short Γ N) (c : Can Γ d) (l : Short Γ d)
    (h : Entries Γ P) (k : Entries Γ Q) :
    Test Γ fun x => ∀ i, valid (N x) (P x) (Q x) (z x i) := by
  apply Can.allNames (A:=fun x => two (d x)) (c.add c)
  intro Y Δ v i b
  exact ((q.pull v).piece (s.pull v) (t.pull v) (p.pull v) (r.pull v) (l.pull v) b).valid
    (h.pull v) (k.pull v) (p.pull v) (r.pull v)

end WilliamsSSE.Paper.Machine
end
