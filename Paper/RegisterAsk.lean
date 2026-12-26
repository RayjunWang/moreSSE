import Paper.RegisterDefine

/-! # Scoped access to a previous level -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {u : X → ℕ → ℕ → ℕ} {D : X → ℕ → ℕ → Prop}

theorem Can.ask (k : ℕ) (p : Can Γ a) (b : Small Γ.size f)
    (r : ∀ x, ∃ M E, (Γ.env x).drop k = M::E ∧ M (a x) (f x)) : Can Γ f := by
  obtain ⟨A,h,g,e⟩ := p.programs
  refine Can.of_run (u:=A.bind ((Term.ask .input).above k)) (g.add b) fun x => ?_
  obtain ⟨M,E,t,q⟩ := r x
  have z := (e x).mono (Nat.le_add_right (h x) (f x))
  exact .bind z ((Run.ask (.input z.out) q (Nat.le_add_left ..)).above k t)

def Prior (Γ : View X) (a : X → ℕ) (D : X → ℕ → ℕ → Prop) (u : X → ℕ → ℕ → ℕ) :=
  ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : Y → ℕ},
    Can Δ i → (∀ y, 0 < a (v y)) → (∀ y, D (v y) (a (v y)-1) (i y)) →
    Can Δ (fun y => u (v y) (a (v y)-1) (i y))

def rows (D : X → ℕ → ℕ → Prop) (u : X → ℕ → ℕ → ℕ) (x : X) : ℕ → Cells
  | 0 => fun _ _ => False
  | j+1 => fun i z => D x j i ∧ u x j i = z

theorem prior (s : Small Γ.size f) (p : ∀ x k, 0 < a x → D x (a x-1) k →
      u x (a x-1) k ≤ f x)
    (t : ∀ x, ∃ E, Γ.env x = rows D u x (a x)::E) : Prior Γ a D u := by
  intro Y Δ v i h e d
  refine Can.ask v.layers h ((s.pull v).mono fun y => p _ _ (e y) (d y)) fun y => ?_
  obtain ⟨V,w⟩ := t (v y)
  refine ⟨_,_,(v.scope y).trans w,?_⟩
  have z := e y
  have b := d y
  generalize a (v y) = j at z b ⊢
  cases j with
  | zero => omega
  | succ j =>
    -- A level j+1 grants access to level j.
    exact ⟨b,rfl⟩

end WilliamsSSE.Paper.Machine
end
