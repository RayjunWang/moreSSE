import Paper.RegisterSplit

/-! # Sound and complete certificates give a deterministic bounded-space decision -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Filter
variable {m l : X → ℕ} {r s : X → ℤ}
  {A B : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {C : ∀ x, Matrix (Fin (n x)) (Fin (l x)) ℤ}
variable {P : X → Prop}

theorem Test.projection (p : Can Γ n) {R : Positions n → Prop} (h : Test (items p) R) :
    Test Γ (fun x => ∃ i, R ⟨x,i⟩) := by
  refine p.existsFin ?_
  intro Y Δ v k t
  exact h.pull (v.item p t.can (fun y => (k y).isLt))

theorem Test.certify (s : Can Γ Γ.size) (c : Badge (Γ.sub P))
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {tag : Y → ℕ}, Can Δ tag →
      ∃ R, Test Δ R ∧ (∀ y, R y → P (v y)) ∧
        ∀ y (p : P (v y)), tag y=c.code ⟨v y,p⟩ → R y) : Test Γ P := by
  obtain ⟨b,t⟩ := c.small
  let n (x : X) := 2^b.eval (Γ.size x)+1
  have a : Can Γ n := ((Can.lit 2).pow (s.polynomial b) ⟨b,fun _ => le_rfl⟩).add (.lit 1)
  obtain ⟨R,q,w,r⟩ := h (origin a) (index a)
  refine (q.projection a).congr fun x => ⟨?_,?_⟩
  · rintro ⟨i,u⟩
    exact w ⟨x,i⟩ u
  intro u
  let i : Fin (n x) := ⟨_,Nat.lt_succ_of_le (t ⟨x,u⟩)⟩
  exact ⟨i,r ⟨x,i⟩ u rfl⟩

theorem Badge.scalar {c : Badge (Γ.sub P)} {w : {x // P x} → ℕ} (h : Can c.view w)
    (s : Can Γ Γ.size) (v : Query Δ Γ) {tag : Y → ℕ} (k : Can Δ tag) :
    ∃ z, Can Δ z ∧ ∀ y (p : P (v y)), tag y=c.code ⟨v y,p⟩ → z y=w ⟨v y,p⟩ := by
  obtain ⟨z,r,e⟩ := h.extend (fun _ => rfl) ((s.pull v).congr v.same) k
  exact ⟨z,r,fun y p a => e y ⟨v y,p⟩ a (v.same y).symm⟩

theorem Badge.matrix {c : Badge (Γ.sub P)}
    {U : ∀ x : {x // P x}, Matrix (Fin (m x)) (Fin (n x)) ℤ}
    (h : Entries c.view U) (a : Can c.view (fun x => m x)) (b : Can c.view (fun x => n x))
    (s : Can Γ Γ.size) (q : Can Γ m) (r : Can Γ n)
    (v : Query Δ Γ) {tag : Y → ℕ} (k : Can Δ tag) :
    ∃ B : ∀ y, Matrix (Fin (m (v y))) (Fin (n (v y))) ℤ, Entries Δ B ∧
      ∀ y (p : P (v y)), tag y=c.code ⟨v y,p⟩ → B y=U ⟨v y,p⟩ := by
  obtain ⟨B,t,l⟩ := h.extend a b (fun _ => rfl) ((s.pull v).congr v.same) k (q.pull v) (r.pull v)
  refine ⟨B,t,fun y p u => ?_⟩
  ext i j
  exact l y ⟨v y,p⟩ u (v.same y).symm i j i j rfl rfl

end WilliamsSSE.Paper.Machine
end
