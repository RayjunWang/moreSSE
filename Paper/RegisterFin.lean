import Paper.ReadableIntegerTable
import Mathlib.Algebra.BigOperators.Fin

/-! # Finite indices with an input-dependent bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {i j : ∀ x, Fin (n x)}

def Index (Γ : View X) {n : X → ℕ} (i : ∀ x, Fin (n x)) :=
  Can Γ (fun x => (i x).val)

theorem Index.can (q : Index Γ i) : Can Γ (fun x => (i x).val) := q

theorem Index.pull (q : Index Γ i) (v : Query Δ Γ) :
    Index Δ (n:=fun y => n (v y)) (fun y => i (v y)) := q.can.pull v

theorem Index.eq (q : Index Γ i) (r : Index Γ j) : Test Γ fun x => i x=j x :=
  (q.can.eq r.can).congr fun _ => Fin.ext_iff.symm

theorem Index.le (q : Index Γ i) (r : Index Γ j) : Test Γ fun x => i x≤j x := q.can.le r.can
theorem Index.lt (q : Index Γ i) (r : Index Γ j) : Test Γ fun x => i x<j x := q.can.lt r.can

theorem Query.slot (p : Can Γ n) :
    Index (items p) (n:=fun z => n z.1) (fun z => z.2) := index p

theorem Index.view (p : Can Γ n) (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))}
    (q : Index Δ (n:=fun y => n (v y)) k) :
    ∃ w : Query Δ (items p), ∀ y, w y = ⟨v y,k y⟩ :=
  ⟨v.item p q.can (fun y => (k y).isLt),fun _ => rfl⟩

theorem Can.existsFin {S : ∀ x, Fin (n x) → Prop} (p : Can Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Test Δ (fun y => S (v y) (k y))) : Test Γ (fun x => ∃ i, S x i) := by
  let B (x : X) (i : ℕ) := ∃ t : i < n x, S x ⟨i,t⟩
  refine (p.some_lt (S:=B) ?_).congr fun x => ?_
  · intro Y Δ v j r t
    refine (h v (k:=fun y => ⟨j y,t y⟩) r).congr fun y => ?_
    exact ⟨fun s => ⟨t y,s⟩,fun ⟨_,s⟩ => s⟩
  · exact ⟨fun ⟨i,_,e,s⟩ => ⟨⟨i,e⟩,s⟩,fun ⟨i,s⟩ => ⟨i,i.isLt,i.isLt,s⟩⟩

theorem Can.allFin {S : ∀ x, Fin (n x) → Prop} (p : Can Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Test Δ (fun y => S (v y) (k y))) : Test Γ (fun x => ∀ i, S x i) := by
  refine (p.existsFin (S:=fun x k => ¬ S x k) ?_).not.congr ?_
  · intro Y Δ v k r; exact (h v r).not
  · intro x; simp

end WilliamsSSE.Paper.Machine
end
