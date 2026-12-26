import Paper.RegisterFlatten

/-! # Computing a vector of cyclic residues one coordinate at a time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}

def Colors (Γ : View X) {N : X → ℕ} (F : ∀ x, SG.Vector (N x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, Fin (N (v y))},
    Index Δ i → Can Δ fun y => (F (v y) (i y)).val

namespace Colors

theorem pull (p : Colors Γ F) (v : Query Δ Γ) : Colors Δ (fun y => F (v y)) := by
  intro Z Θ w i t
  exact p (v.comp w) t

theorem get (p : Colors Γ F) {i : ∀ x, Fin (N x)} (h : Index Γ i) :
    Can Γ (fun x => (F x (i x)).val) := p (Query.id Γ) h

theorem congr (p : Colors Γ F) (e : ∀ x, F x=H x) : Colors Γ H := funext e ▸ p

theorem zero : Colors Γ (fun x => (0:SG.Vector (N x))) := by
  intro Y Δ v i t
  exact .lit 0

theorem add (p : Colors Γ F) (q : Colors Γ H) :
    Colors Γ fun x => F x+H x := by
  intro Y Δ v i t
  exact ((p v t).add (q v t)).mod (t.can.add (.lit 1))

theorem neg (p : Colors Γ F) : Colors Γ fun x => -F x := by
  intro Y Δ v i t
  have b := t.can.add (.lit 1)
  exact (b.sub (p v t)).mod b

theorem ite (s : Test Γ S) [DecidablePred S] (p : Colors Γ F) (q : Colors Γ H) :
    Colors Γ fun x => if S x then F x else H x := by
  intro Y Δ v i t
  refine ((s.pull v).ite (p v t) (q v t)).congr fun y => ?_
  simp only
  split <;> rfl

theorem branch (s : Test Γ S) (p : Colors (Γ.sub S) fun z => F z)
    (q : Colors (Γ.sub fun z => ¬ S z) fun z => F z) : Colors Γ F := by
  intro Y Δ v i t
  apply (s.pull v).branch
  · let w := Query.incl Δ fun y => S (v y)
    exact p ((v.comp w).into fun y => y.property) (t.pull w)
  · let w := Query.incl Δ fun y => ¬ S (v y)
    exact q ((v.comp w).into fun y => y.property) (t.pull w)

theorem val_sum {r : ℕ} {α : Type} [NeZero r] (s : Finset α) (f : α → Fin r) :
    (∑ j ∈ s, f j).val = (∑ j ∈ s, (f j).val) % r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [sum_insert h,sum_insert h,Fin.val_add,ih,Nat.add_mod_mod]

end Colors

end WilliamsSSE.Paper.Machine
end
