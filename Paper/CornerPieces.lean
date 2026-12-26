import Paper.CornerColors

/-! # Reading a factored matrix as an ordered chain of rational arrows -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s m k ℓ N r : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {u v : (Local.Mat n)ˣ}
variable {S : Type} [AddCommGroup S] {τ σ : E → S}

inductive Pieces (A : Fraction e e → Prop) (B : Fraction e f → Prop) :
    ℕ → Fraction e f → Prop where
  | last {p} (h : B p) : Pieces A B 0 p
  | first {p q k} (h : A p) (t : Pieces A B k q) : Pieces A B (k+1) (p.paste q)

def Small (Λ : Subring E) (o : Basis (Fin s) ℚ E) (ℓ : ℕ) (σ : E → S)
    (p : Fraction e f) :=
  σ p.forward = 0 ∧ Den Λ o ℓ ℓ p.forward ∧ Den Λ o ℓ ℓ p.back

theorem Den.mono {a d : ℕ} (h : Den Λ o a d x) (p : a≤ℓ) (q : d≤ℓ) : Den Λ o ℓ ℓ x := by
  obtain ⟨m,nz,g,i,t⟩ := h
  exact ⟨m,nz,g.trans (Nat.pow_le_pow_right (by decide) p),i,fun j =>
    (t j).trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) q)⟩

theorem piece (a : BasisSize Λ o e b N) (d : BasisSize Λ o f c N) (w : Forms.Fits N r)
    (p : Frames.Acts (vertex o c) (vertex o b) u) (l : Frames.Size k u)
    (t : endRead a.toData c τ u=0) (g : k≤ℓ) (j : price n r r k ≤ ℓ) :
    ∃ q : Fraction e f, Small Λ o ℓ τ q ∧ q.matrix b c = (u:Local.Mat n) := by
  obtain ⟨q,h,y⟩ := recover_frame a.toData d.toData p
  unfold endRead at t
  rw [read_pair a.fixed q h] at t
  refine ⟨q,⟨t,?_,?_⟩,h⟩
  · apply Den.mono _ g j
    apply measured a d w w q.src
    rw [show array b c q.src = _ from h];exact l.1
  · apply Den.mono _ g j
    apply measured d a w w q.dst
    rw [show array c b q.dst = _ from y];exact l.2

end WilliamsSSE.Paper.Corner
end
