import Paper.RegisterHalves

/-! # Deterministic bounded reachability -/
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

theorem Edges.path (h : Edges Γ A g) (s : Can Γ fun x => (A x).size)
    (p : Can Γ m) (q : Named Γ A u) (b : Named Γ A w) :
    Test Γ fun x => Path (g x) (m x) (u x) (w x) := by
  let D (x) (l : ℕ) (z : I x × I x × Fin (m x+1)) := z.2.2.val≤2^l
  let R (x) (_ : ℕ) (z : I x × I x × Fin (m x+1)) := Path (g x) z.2.2.val z.1 z.2.1
  have c := p.add (.lit 1)
  refine Test.labeled (D:=D) (R:=R) p.levels p.length (s.mul (s.mul c))
    (Named.question s p q b p (fun _ => le_rfl)) (fun _ => (level_low _).le) ?_
  intro Y Δ v l i t y _ e prior
  have a := s.pull v
  have c₁ := c.pull v
  unfold questions at y
  obtain ⟨x,z⟩ := y.split (a.mul c₁)
  obtain ⟨j,f₀⟩ := z.split c₁
  have f : Can Δ (fun y => (i y).2.2.val) := f₀
  apply t.zero.by_cases
  · let r := Query.incl Δ (fun y => l y=0)
    refine (((x.eq j).or (f.zero.not.and (h v x j))).pull r).congr fun z => single_iff ?_
    exact (e (r z)).trans (by rw [show l (r z)=0 from z.property])
  · let r := Query.incl Δ (fun y => l y≠0)
    refine (Can.existsNames (A:=fun z => A (v (r z)))
      (S:=fun z y => Path (g (v (r z))) ((i (r z)).2.2.val/2) (i (r z)).1 y ∧
        Path (g (v (r z))) ((i (r z)).2.2.val-(i (r z)).2.2.val/2) y (i (r z)).2.1)
      (a.pull r) ?_).congr fun _ => split_iff
    intro Z Θ w j₀ d
    let o := r.comp w
    have r₀ (z) : 0 < l (o z) := Nat.pos_of_ne_zero (w z).property
    have r₁ (z) := halves (r₀ z) (e (o z))
    have r₂ (z) := Nat.le_of_lt_succ (i (o z)).2.2.isLt
    have m₀ := p.pull (v.comp o)
    have m₁ := a.pull o
    have f₁ := f.pull o
    have g₁ := f₁.div (.lit 2)
    exact (prior o (Named.question m₁ m₀ (x.pull o) d g₁
      (fun z => (Nat.div_le_self _ _).trans (r₂ z))) r₀ (fun z => (r₁ z).1)).and
      (prior o (Named.question m₁ m₀ d (j.pull o) (f₁.sub g₁)
      (fun z => (Nat.sub_le _ _).trans (r₂ z))) r₀ (fun z => (r₁ z).2))

end WilliamsSSE.Paper.Machine
end
