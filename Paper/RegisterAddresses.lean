import Paper.ReadableMatrix

/-! # Using a bounded address for a family of objects -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

variable {I : X → Type} {addr : ∀ x, I x → ℕ} {D : ∀ x, ℕ → I x → Prop}
  {u : ∀ x, ℕ → I x → ℤ} {c : X → ℕ}

def Domain (D : ∀ x, ℕ → I x → Prop) (addr : ∀ x, I x → ℕ) (x : X) (l k : ℕ) :=
  ∃ i, D x l i ∧ addr x i=k

open Classical in
def entry (D : ∀ x, ℕ → I x → Prop) (addr : ∀ x, I x → ℕ) (u : ∀ x, ℕ → I x → ℤ)
    (x : X) (l k : ℕ) :=
  if h : Domain D addr x l k then u x l h.choose else 0

theorem entry_eq (e : ∀ x, Function.Injective (addr x)) {x l i} (h : D x l i) :
    entry D addr u x l (addr x i) = u x l i := by
  have r : Domain D addr x l (addr x i) := ⟨i,h,rfl⟩
  rw [entry,dif_pos r,e x r.choose_spec.2]

def PriorCells (Γ : View X) (l : X → ℕ) (D : ∀ x, ℕ → I x → Prop) (addr : ∀ x, I x → ℕ)
    (u : ∀ x, ℕ → I x → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, I (v y)},
    Can Δ (fun y => addr (v y) (i y)) → (∀ y, 0<l (v y)) →
    (∀ y, D (v y) (l (v y)-1) (i y)) → Signed Δ (fun y => u (v y) (l (v y)-1) (i y))

theorem Signed.cells {f : ∀ x, I x}
    (p : Can Γ a) (t : Small Γ.size fun x => 2^a x)
    (q : Can Γ b) (r : Can Γ c) (j : Can Γ fun x => addr x (f x))
    (e : ∀ x, D x (a x) (f x)) (inj : ∀ x, Function.Injective (addr x))
    (s : ∀ x l i, l ≤ a x → D x l i → addr x i < b x ∧ (u x l i).natAbs < 2^c x)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l : Y → ℕ} {i : ∀ y, I (v y)},
      Can Δ l → Can Δ (fun y => addr (v y) (i y)) →
      (∀ y, l y ≤ a (v y)) → (∀ y, D (v y) (l y) (i y)) →
      PriorCells Δ l (fun y => D (v y)) (fun y => addr (v y)) (fun y => u (v y)) →
      Signed Δ (fun y => u (v y) (l y) (i y))) :
    Signed Γ (fun x => u x (a x) (f x)) := by
  refine (Signed.table (u:=entry D addr u) (D:=Domain D addr)
    p t q r j (fun x => ⟨_,e x,rfl⟩) ?_ ?_).congr fun x => entry_eq inj (e x)
  · rintro x l _ w ⟨i,d,rfl⟩
    rw [entry_eq inj d]
    exact s x l i w d
  intro Y Δ v l k z d b₀ u₀ prev
  choose i di eq using u₀
  refine (h v (i:=i) z (d.congr fun y => (eq y).symm) b₀ di ?_).congr ?_
  · intro Z Θ w b n s₀ z₀
    exact (prev w n s₀ fun z => ⟨_,z₀ z,rfl⟩).congr fun z => entry_eq inj (z₀ z)
  · intro y
    rw [← eq y,entry_eq inj (di y)]

end WilliamsSSE.Paper.Machine
end
