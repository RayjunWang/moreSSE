import Paper.RegisterChoose

/-! # Boolean tables with finite labels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {A : ∀ x, Numbers (I x)} {u w : ∀ x, I x} {S : ∀ x, I x → Prop}
variable {D R : ∀ x, ℕ → I x → Prop}

def Earlier (Γ : View X) {I : X → Type} (A : ∀ x, Numbers (I x))
    (a : X → ℕ) (D R : ∀ x, ℕ → I x → Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {j : ∀ y, I (v y)},
    Named Δ (fun y => A (v y)) j → (∀ y, 0<a (v y)) →
    (∀ y, D (v y) (a (v y)-1) (j y)) →
    Test Δ (fun y => R (v y) (a (v y)-1) (j y))

theorem Test.labeled (p : Can Γ a) (t : Short Γ a) (s : Can Γ fun x => (A x).size)
    (q : Named Γ A u) (e : ∀ x, D x (a x) (u x))
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l : Y → ℕ} {i : ∀ y, I (v y)},
      Can Δ l → Named Δ (fun y => A (v y)) i →
      (∀ y, l y ≤ a (v y)) → (∀ y, D (v y) (l y) (i y)) →
      Earlier Δ (fun y => A (v y)) l (fun y => D (v y)) (fun y => R (v y)) →
      Test Δ (fun y => R (v y) (l y) (i y))) :
    Test Γ (fun x => R x (a x) (u x)) := by
  let F (x) (l i : ℕ) := ∃ j, ((A x).key j).val=i ∧ D x l j
  let g (x) (l i : ℕ) := bit (∃ j, ((A x).key j).val=i ∧ R x l j)
  have b (x) (l) (j : I x) : g x l ((A x).key j).val=bit (R x l j) := by
    unfold g
    simp only [← Fin.ext_iff,Equiv.apply_eq_iff_eq,exists_eq_left]
  refine Can.congr (f:=fun x => g x (a x) ((A x).key (u x)).val) ?_ fun x => b x _ _
  apply p.table (D:=F) (u:=g) t.bound q.can (fun x => ⟨u x,rfl,e x⟩)
  · refine ⟨_,s.bound.add (.const 1),?_⟩
    rintro x l _ _ ⟨j,rfl,_⟩
    exact ⟨((A x).key j).isLt.le.trans (Nat.le_add_right ..),
      (bit_le _).trans (Nat.le_add_left ..)⟩
  intro Y Δ v l i c z r f₀ prior
  choose j y₀ y₁ using f₀
  have w : Earlier Δ (fun y => A (v y)) l (fun y => D (v y)) (fun y => R (v y)) := by
    intro Z Θ o m b₀ t₀ d₀
    exact (prior o b₀.can t₀ (fun z => ⟨m z,rfl,d₀ z⟩)).congr fun z => b _ _ _
  refine (h v c (i:=j) (z.congr fun y => (y₀ y).symm) r y₁ w).can.congr ?_
  intro y
  rw [← y₀ y,b]

end WilliamsSSE.Paper.Machine
end
