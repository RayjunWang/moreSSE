import Paper.TimeLabeledMatrix

/-! # Pair indices and scalar products -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset
variable {I J : X → Type}
variable {m : X → ℕ}

def grid (p : Brief Γ m) (q : Brief Γ n) :
    Labels Γ (fun x => Fin (m x) × Fin (n x)) :=
  ⟨_,p.mul q,fun _ => finProdFinEquiv⟩

variable {p : Brief Γ m} {q : Brief Γ n} {i : ∀ x, Fin (m x) × Fin (n x)}

theorem Known.fst (h : Known (grid p q) i) : Index Γ (fun x => (i x).1) := by
  apply Can.congr (h.index.can.div q.can)
  intro x
  exact congrArg (fun z => (z.1 : Fin (m x)).val) (finProdFinEquiv.symm_apply_apply (i x))

theorem Known.snd (h : Known (grid p q) i) : Index Γ (fun x => (i x).2) := by
  apply Can.congr (h.index.can.mod q.can)
  intro x
  exact congrArg (fun z => (z.2 : Fin (n x)).val) (finProdFinEquiv.symm_apply_apply (i x))

theorem grid_known (p : Brief Γ m) (q : Brief Γ n)
    {l : ∀ x, Fin (m x)} {k : ∀ x, Fin (n x)} (a : Index Γ l) (b : Index Γ k) :
    Known (grid p q) (fun x => (l x,k x)) :=
  b.can.add (q.can.mul a.can)

theorem Column.dot [∀ x, Fintype (I x)] {D : Labels Γ I} {r s : ∀ x, I x → ℤ}
    (p : Column D r) (q : Column D s) : Signed Γ (fun x => r x ⬝ᵥ s x) := by
  refine D.sum (u:=fun x i => r x i*s x i) ?_
  intro Y Δ v i c
  exact (p v c).mul (q v c)

end WilliamsSSE.Paper.Fast
end
