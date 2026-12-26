import Paper.RegisterSemantics

/-! # Closed programs have polynomial stack and exponential call bounds -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

theorem branches (m t : ℕ) : (2^m+4)^t ≤ 2^((m+3)*t) := by
  rw [pow_mul, pow_add]
  refine Nat.pow_le_pow_left ?_ _
  have v : 0 < (2:ℕ)^m := pow_pos (by decide) _
  rw [show (2:ℕ)^3=8 from rfl]
  omega

/-- At most P(n) binary digits per register and P(n) active frames,
with a fixed number of registers in a frame. The work estimate counts
the total nodes visited by depth-first evaluation, including all rescans. -/
def Measures (u : Term) (n tag y : ℕ) (P : Polynomial ℕ) :=
  Run (2^P.eval n-1) [] u tag y ∧
    (u.eval [] tag).value = y ∧ (u.eval [] tag).height ≤ P.eval n ∧
    (u.eval [] tag).calls ≤ 2^P.eval n

theorem Can.implementation (v : Can Γ f) (h : ∀ x, Γ.env x = []) :
    ∃ u : Term, ∃ P : Polynomial ℕ, ∀ x, Measures u (Γ.size x) (Γ.tag x) (f x) P := by
  obtain ⟨u,p,a⟩ := v
  let t := u.usage.comp p
  let P := p+1+t+(p+C 3)*t
  refine ⟨u,P,fun x => ?_⟩
  have g := a x
  rw [h x] at g
  have r := g.evaluates 0 [] .nil
  rw [zero_add,← eval_comp] at r
  change Valid _ (t.eval (Γ.size x)) _ _ at r
  have s : P.eval (Γ.size x) = p.eval (Γ.size x)+1+t.eval (Γ.size x)+
      (p.eval (Γ.size x)+3)*t.eval (Γ.size x) := by
    simp only [P,eval_add,eval_one,eval_mul,eval_C]
  refine ⟨g.mono ?_,r.1,r.2.1.trans (by omega),
    (r.2.2.trans (branches _ _)).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have j : (2:ℕ)^(p.eval (Γ.size x)) < 2^(P.eval (Γ.size x)) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  omega

theorem PSPACE.decision {S : X → Prop} (v : PSPACE Γ S) (h : ∀ x, Γ.env x = []) :
    ∃ u : Term, ∃ P : Polynomial ℕ, ∀ x, ∃ y, Measures u (Γ.size x) (Γ.tag x) y P ∧
      (S x ↔ y=0) := by
  obtain ⟨f,g,b⟩ := v
  obtain ⟨u,p,c⟩ := g.implementation h
  exact ⟨u,p,fun x => ⟨_,c x,b x⟩⟩

end WilliamsSSE.Paper.Machine
end
