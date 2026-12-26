import Paper.RegisterWeighted

/-! # Mixed radix decoding of vertices and matrix labels -/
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

theorem Can.base (p : Can Γ N) : Can Γ (fun x => Address.base (N x)) :=
  ((Can.lit 2).mul p).add (.lit 1)

theorem Can.labelCount (p : Can Γ N) (q : Can Γ n) (r : Short Γ n) :
    Can Γ (fun x => labels (n x) (N x)) := p.base.power (q.mul q) (r.mul r)

theorem Can.nodeCount (p : Can Γ N) (q : Can Γ n) (r : Short Γ n)
    (t : Can Γ s) (b : Short Γ s) :
    Can Γ (fun x => vertices (s x) (n x) (N x)) :=
  p.base.power ((q.mul q).mul (t.add (.lit 1))) ((r.mul r).mul (b.add (.const 1)))

theorem Index.packed {i : ∀ x, Fin (m x)} {j : ∀ x, Fin (n x)}
    (a : Index Γ i) (b : Index Γ j) (q : Can Γ n) :
    Index Γ (fun x => finProdFinEquiv (i x,j x)) := b.can.add (q.mul a.can)

theorem Can.cell {e : ∀ x, I x ≃ Fin (k x)} {z : ∀ x, I x}
    {b : ∀ x, Address.Box (k x) (N x)}
    (p : Can Γ N) (r : Short Γ k) (a : Index Γ b)
    (i : Index Γ (fun x => e x (z x))) :
    Signed Γ fun x => Address.cell (e x) (b x) (z x) :=
  Signed.difference (p.base.decompose i.can
    (r.mono fun _ => (Fin.isLt _).le) a.can).read p.read fun _ => rfl

theorem Index.matrix (a : Index Γ a₀) (p : Can Γ N) (q : Can Γ n) (r : Short Γ n) :
    Entries Γ (fun x => Address.matrix (a₀ x)) := by
  intro Y Δ v i j b c
  exact (p.pull v).cell (e:=fun y => Address.pair (n (v y)))
    (z:=fun y => (i y,j y)) ((r.mul r).pull v) (a.pull v) (b.packed c (q.pull v))

theorem Index.tuple {j : ∀ x, Option (Fin (s x))}
    (a : Index Γ u) (c : Named Γ (fun x => Numbers.option (s x)) j)
    (p : Can Γ N) (q : Can Γ n) (r : Short Γ n) (t : Can Γ s) (b : Short Γ s) :
    Entries Γ (fun x => Address.tuple (u x) (j x)) := by
  intro Y Δ v i l y z
  have d : Index Δ (fun x => (finSuccEquiv (s (v x))).symm (j (v x))) := c.can.pull v
  exact (p.pull v).cell (e:=fun x => Address.index (s (v x)) (n (v x)))
    (z:=fun x => ((i x,l x),j (v x)))
    (((r.mul r).mul (b.add (.const 1))).pull v) (a.pull v)
    ((y.packed z (q.pull v)).packed d ((t.pull v).add (.lit 1)))

end WilliamsSSE.Paper.Machine
end
