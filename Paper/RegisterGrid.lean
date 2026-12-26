import Paper.RegisterLong

/-! # Reading matrix families on any set of tagged inputs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {m : X → ℕ} {r s : Y → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}

abbrev Grid (m n : X → ℕ) := Positions (fun z : Positions m => n z.1)
def grid (p : Can Γ m) (q : Can Γ n) : View (Grid m n) := items (q.pull (origin p))

theorem Entries.asGrid (h : Entries Γ A) (p : Can Γ m) (q : Can Γ n) :
    Signed (grid p q) (fun z => A z.1.1 z.1.2 z.2) := by
  let t := q.pull (origin p)
  exact h ((origin p).comp (origin t)) ((Query.slot p).pull (origin t)) (Query.slot t)

theorem Entries.fromGrid (p : Can Γ m) (q : Can Γ n)
    (h : Signed (grid p q) (fun z => A z.1.1 z.1.2 z.2)) : Entries Γ A := by
  intro Z Θ u i j a b
  let v := u.item p a.can (fun z => (i z).isLt)
  exact h.pull (v.item (q.pull (origin p)) b.can (fun z => (j z).isLt))

theorem Entries.extend (h : Entries Γ A) (p : Can Γ m) (q : Can Γ n)
    (e : ∀ x, Γ.env x=[]) (t : Can Δ Δ.size) {tag : Y → ℕ} (k : Can Δ tag)
    (a : Can Δ r) (b : Can Δ s) :
    ∃ B : ∀ y, Matrix (Fin (r y)) (Fin (s y)) ℤ, Entries Δ B ∧
      ∀ y x, tag y=Γ.tag x → Δ.size y=Γ.size x →
        ∀ (i : Fin (r y)) (j : Fin (s y)) (i' : Fin (m x)) (j' : Fin (n x)), i.val=i'.val → j.val=j'.val → B y i j=A x i' j' := by
  let l := b.pull (origin a)
  let v := (origin a).comp (origin l)
  obtain ⟨g,c,d⟩ := (h.asGrid p q).extend (fun z => e z.1.1) (t.pull v)
    (((k.pull v).pair ((index a).pull (origin l))).pair (index l))
  refine ⟨fun y i j => g ⟨⟨y,i⟩,j⟩,fromGrid a b c,?_⟩
  intro y x u w i j i' j' hi hj
  exact d ⟨⟨y,i⟩,j⟩ ⟨⟨x,i'⟩,j'⟩ (congrArg₂ Nat.pair (congrArg₂ Nat.pair u hi) hj) w

end WilliamsSSE.Paper.Machine
end
