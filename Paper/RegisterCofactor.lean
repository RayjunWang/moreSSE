import Paper.RegisterPrefixes

/-! # Access to the transformed column for an arbitrary minor -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {d m k r : X → ℕ}
open Matrix Minors MinorWeights
variable {A : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ} {c : X → ℕ}
  {u : ∀ x, Fin (n x) → Fin (m x)}

variable {j i : ∀ x, Fin (n x)} {z : X → ℤ}

theorem Entries.candidate {v : ∀ x, Fin ((j x).val+1) → Fin (m x)}
    (p : Entries Γ A) (h : Short Γ n) (t : PositionsOf Γ v)
    (g : Signed Γ z) (c : Index Γ j) (b : Index Γ i) :
    Signed Γ fun x => Minors.candidate (A x) (j x).isLt (z x) (v x) (i x) := by
  have u := p.submatrix (PositionsOf.cast (fun x => (j x).isLt)) t
  have q := c.can.add (.lit 1)
  have o := u.adj q (h.mono (fun x => (j x).isLt)).bound
  have e : Index Γ (n:=fun x => (j x).val+1) (fun x => Fin.last (j x).val) := c
  refine Signed.sumFin (u:=fun x a => A x (i x) (v x a) *
    ((Minors.minor (A x) (j x).isLt (v x)).adjugate a (Fin.last _)/z x)) q ?_
  intro Y Δ w l k
  exact (p w (b.pull w) (t w k)).mul ((o w k (e.pull w)).div (g.pull w))

theorem Entries.candidates (p : Entries Γ A) (h : Short Γ n)
    (q : Can Γ m) (r : ∀ x, 0<m x) (g : Signed Γ z) (c : Index Γ j) (b : Index Γ i) :
    Listed Γ (fun x => columns ((j x).val+1) (r x))
      (fun x v => Minors.candidate (A x) (j x).isLt (z x) v (i x)) := by
  have l := h.mono (b:=fun x => (j x).val+1) (fun x => (j x).isLt)
  refine ⟨q.power (c.can.add (.lit 1)) l,?_⟩
  intro Y Δ w k y _
  exact (p.pull w).candidate (h.pull w)
    (chosen_columns (q.pull w) (fun _ => r _) (l.pull w) y)
    (g.pull w) (c.pull w) (b.pull w)

end WilliamsSSE.Paper.Machine
end
