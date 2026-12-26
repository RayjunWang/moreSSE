import Paper.CheckRecurrent

/-! # Counting and locating elements of an accessible subset -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
variable {m l k q u η : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}
open Finset
open Williams.Components hiding Allowed Recurrent Phases
variable {i j : ∀ x, Fin (m x)}
  {g : ∀ x, Fin (m x) → ℕ} {h : ∀ x, Fin (n x) → ℕ}

theorem Can.countFin {P : ∀ x, Fin (m x) → Prop} [∀ x, DecidablePred (P x)]
    (a : Can Γ m) (t : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ)
      {i : ∀ y, Fin (m (v y))}, Index Δ i → Test Δ (fun y => P (v y) (i y))) :
    Can Γ fun x => (univ.filter (P x)).card := by
  have g := a.sumFin (u:=fun x j => bit (P x j)) (fun v _ p => (t v p).can)
  refine g.congr fun x => ?_
  rw [card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases z : P x i <;> simp [bit,z]

theorem Can.findFin (a : Can Γ m) (t : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ)
      {j : ∀ y, Fin (m (v y))}, Index Δ j → Test Δ (fun y => i (v y) = j y)) :
    Index Γ i := by
  refine Can.supplied (f:=fun x => (i x).val) (fun _ => (Fin.isLt _).le) a ?_
  intro Y Δ v l p _
  have u : Test Δ fun y => ∃ j : Fin (m (v y)), i (v y)=j ∧ j.val=l y := by
    refine (a.pull v).existsFin ?_
    intro Z Θ w j e
    exact (t (v.comp w) e).and (e.can.eq (p.pull w))
  exact u.congr fun _ => by simp

def Values (Γ : View X) {m : X → ℕ} (g : ∀ x, Fin (m x) → ℕ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, Fin (m (v y))},
    Index Δ i → Can Δ (fun y => g (v y) (i y))

theorem Values.pull (t : Values Γ g) (v : Query Δ Γ) :
    Values Δ fun y => g (v y) := fun _ _ w _ z => t (v.comp w) z

theorem Values.get (t : Values Γ g) (v : Index Γ i) :
    Can Γ fun x => g x (i x) := t (Query.id _) v

end WilliamsSSE.Paper.Machine
end
