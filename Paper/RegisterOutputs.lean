import Paper.RegisterSketch

/-! # All representatives of local quotient generators are readable -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
open Address (Label Node base vertices labels tuple matrix)
variable {s N δ : X → ℕ} {u v : ∀ x, Node (s x) (n x) (N x)}
  {a₀ b₀ : ∀ x, Label (n x) (N x)} {w : ∀ x, Option (Fin (s x)) → ℤ}
variable {z : ∀ x, Ticket (n x) (N x)}
open Filter
variable {o : ∀ x, Node (s x) (n x) (N x)}

theorem Recorded.localDivide {D : ∀ x, Board (n x)} (p : Compact Γ D) (r : Short Γ n)
    (c : Brief Γ (fun x => (d x:ℤ))) (t : ∀ x, 0<d x) :
    Recorded Γ (fun x => Local.divide (d x) (D x)) := by
  have g := Recorded.div (p.store r r) c (fun x => by exact_mod_cast (t x).ne')
  exact g.congr fun x => by rw [Int.cast_natCast];rfl

namespace GraphWidth

theorem paths (p : GraphWidth Γ s n N d) :
    Recorded Γ (fun x => outLabel (w x) (d x) (u x) (v x)) ∧
    Recorded Γ (fun x => inLabel (w x) (d x) (u x) (v x)) := by
  obtain ⟨c,t,a,b⟩ := ((p.data w).and ((p.index u).and (p.index v))).exists
  obtain ⟨i,j⟩ := t.numerators a b t.vertices
  have r : Brief Γ (fun x => ((d x ^ vertices (s x) (n x) (N x) : ℕ):ℤ)) :=
    ((Brief.natural p.scale).pow p.nodes).congr fun x => (Nat.cast_pow ..).symm
  exact ⟨.localDivide (.onBadge i) p.rank r (fun _ => pow_pos (p.pos _) _),
    .localDivide (.onBadge j) p.rank r (fun _ => pow_pos (p.pos _) _)⟩

theorem edge (p : GraphWidth Γ s n N d) :
    Recorded Γ (fun x => Ticket.go (z x) (d x)) := by
  obtain ⟨c,t,a⟩ := ((p.data (fun _ _ => 0)).and (p.name z)).exists
  exact (Recorded.localDivide (.onBadge (t.both a).1) p.rank
    (.natural p.scale) p.pos).congr fun x => divide_forward (p.pos x) _

theorem loop (p : GraphWidth Γ s n N d) {M : ∀ x, Local.Mat (n x)}
    (h : ∀ x, M x ∈ labelsAt (w x) (d x) (o x)) : Recorded Γ M := by
  choose u v t _ _ _ z using h
  have r : Few Γ (fun x => Fin (n x)) := by simpa [Few] using p.rank
  exact ((((p.paths (w:=w) (u:=o) (v:=u)).1.mul (p.edge (z:=t)) r).mul
    (p.paths (w:=w) (u:=o) (v:=v)).2 r)).congr fun x => (z x).symm

end GraphWidth

end WilliamsSSE.Paper.Machine
end
