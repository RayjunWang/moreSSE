import Paper.ReadableMatrixTable

/-! # Uniform bounds over a variable finite domain -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Matrix
variable {m l : X → ℕ}
  {A B : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {C : ∀ x, Matrix (Fin (n x)) (Fin (l x)) ℤ}

theorem Can.envelope {S : ∀ x, Fin (n x) → ℕ → Prop} (p : Can Γ n)
    (m : ∀ x i a b, S x i a → a ≤ b → S x i b)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, Fin (n (v y))},
      Index Δ i → ∃ c, Can Δ c ∧ ∀ y, S (v y) (i y) (c y)) :
    ∃ c, Can Γ c ∧ ∀ x i, S x i (c x) := by
  obtain ⟨l,r,t⟩ := h (origin p) (Query.slot p)
  have w : Can Γ (fun x => ∑ i, l ⟨x,i⟩) := by
    apply Can.sumFin p
    intro Y Δ v k z
    exact r.pull (v.item p z.can fun _ => Fin.isLt _)
  refine ⟨_,w,fun x i => m x i (l ⟨x,i⟩) _ (t ⟨x,i⟩) ?_⟩
  exact single_le_sum (f:=fun i => l ⟨x,i⟩) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem Entries.width (p : Entries Γ A) (r : Can Γ m) (s : Can Γ n) :
    ∃ c, Can Γ c ∧ ∀ x i j, (A x i j).natAbs < 2^c x := by
  refine r.envelope (S:=fun x i b => ∀ j, (A x i j).natAbs < 2^b)
    (fun _ _ _ _ w h j => (w j).trans_le (Nat.pow_le_pow_right (by decide) h)) ?_
  intro Y Δ v i t
  refine (s.pull v).envelope (S:=fun y j b => (A (v y) (i y) j).natAbs < 2^b)
    (fun _ _ _ _ w h => w.trans_le (Nat.pow_le_pow_right (by decide) h)) ?_
  intro Z Θ w k b
  exact (p (v.comp w) (t.pull w) b).abs.width

theorem Entries.branch {S : X → Prop} (t : Test Γ S) (p : Entries (Γ.sub S) fun y => A y)
    (q : Entries (Γ.sub fun y => ¬ S y) fun y => A y) : Entries Γ A := by
  intro Y Δ v i j r b
  apply Signed.branch (t.pull v)
  · let w := Query.incl Δ fun y => S (v y)
    exact p ((v.comp w).into fun y => y.property) (r.pull w) (b.pull w)
  · let w := Query.incl Δ fun y => ¬ S (v y)
    exact q ((v.comp w).into fun y => y.property) (r.pull w) (b.pull w)

end WilliamsSSE.Paper.Machine
end
