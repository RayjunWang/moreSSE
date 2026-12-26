import Paper.RegisterLabeled
import Paper.Reach

/-! # The bounded queries of the midpoint search -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {A : ∀ x, Numbers (I x)} {u w : ∀ x, I x} {S : ∀ x, I x → Prop}
variable {g : ∀ x, I x → I x → Prop}
open Search

def Edges (Γ : View X) {I : X → Type} (A : ∀ x, Numbers (I x))
    (g : ∀ x, I x → I x → Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i j : ∀ y, I (v y)},
    Named Δ (fun y => A (v y)) i → Named Δ (fun y => A (v y)) j →
    Test Δ (fun y => g (v y) (i y) (j y))

theorem Edges.pull (p : Edges Γ A g) (v : Query Δ Γ) :
    Edges Δ (fun y => A (v y)) (fun y => g (v y)) := by
  intro Z Θ w i j a b
  exact p (v.comp w) a b

section
variable {V : Type} {m l : ℕ} {u w : V} {E : V → V → Prop}

theorem single_iff (h : m≤2^0) : (u=w ∨ m≠0 ∧ E u w) ↔ Path E m u w := by
  have e : m=0 ∨ m=1 := by rw [pow_zero] at h;omega
  rcases e with rfl|rfl
  · simp [Search.zero]
  · simp [Search.one,Next]

theorem halves (f : 0<l) (h : m≤2^l) : m/2≤2^(l-1) ∧ m-m/2≤2^(l-1) := by
  rw [show l = l-1+1 by omega,pow_succ] at h
  omega

theorem split_iff :
    (∃ v, Path E (m/2) u v ∧ Path E (m-m/2) v w) ↔ Path E m u w := by
  have h : m/2+(m-m/2)=m := by omega
  constructor
  · rintro ⟨v,b,c⟩
    exact h ▸ b.join c
  · intro p
    exact Path.split (h.symm ▸ p)

def questions (A : Numbers V) (m : ℕ) := A.pair (A.pair (Numbers.fin (m+1)))
end

theorem Named.question (s : Can Γ fun x => (A x).size) (p : Can Γ m)
    (q : Named Γ A u) (b : Named Γ A w) (t : Can Γ k) (e : ∀ x, k x≤m x) :
    Named Γ (fun x => questions (A x) (m x)) (fun x => (u x,w x,⟨k x,Nat.lt_succ_of_le (e x)⟩)) := by
  have a := p.add (.lit 1)
  exact (t.add (a.mul b.can)).add ((s.mul a).mul q.can)

end WilliamsSSE.Paper.Machine
end
