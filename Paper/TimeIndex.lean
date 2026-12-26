import Paper.TimeSum

/-! # Computable indices on polynomially many positions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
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

theorem Brief.existsFin {S : ∀ x, Fin (n x) → Prop} (p : Brief Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Test Δ (fun y => S (v y) (k y))) : Test Γ (fun x => ∃ i, S x i) := by
  let B (x : X) (i : ℕ) := ∃ t : i < n x, S x ⟨i,t⟩
  refine (p.some_lt (S:=B) ?_).congr fun x => ?_
  · intro Y Δ v j r t
    refine (h v (k:=fun y => ⟨j y,t y⟩) r).congr fun y => ?_
    exact ⟨fun s => ⟨t y,s⟩,fun ⟨_,s⟩ => s⟩
  · exact ⟨fun ⟨i,_,e,s⟩ => ⟨⟨i,e⟩,s⟩,fun ⟨i,s⟩ => ⟨i,i.isLt,i.isLt,s⟩⟩

theorem Brief.allFin {S : ∀ x, Fin (n x) → Prop} (p : Brief Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Test Δ (fun y => S (v y) (k y))) : Test Γ (fun x => ∀ i, S x i) := by
  refine (p.existsFin (S:=fun x k => ¬ S x k) ?_).not.congr ?_
  · intro Y Δ v k r; exact (h v r).not
  · intro x; simp


theorem Index.brief {i : ∀ x, Fin (n x)} (v : Index Γ i) (p : Brief Γ n) :
    Brief Γ (fun x => (i x).val) :=
  ⟨v.can,p.short.mono (fun _ => (i _).isLt.le)⟩

open Finset

theorem Brief.sumFin {u : ∀ x, Fin (n x) → ℕ} (p : Brief Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Can Δ (fun y => u (v y) (k y))) : Can Γ (fun x => ∑ i, u x i) := by
  let a (x : X) (j : ℕ) := if d : j < n x then u x ⟨j,d⟩ else 0
  have s : Scan Γ n a := by
    intro Y Δ v i k t
    exact (h v (k:=fun y => ⟨i y,t y⟩) k).congr fun y => by unfold a;rw [dif_pos (t y)]
  exact (p.sum (u:=a) s).congr fun _ => (sum_fin_eq_sum_range _).symm

end WilliamsSSE.Paper.Fast
end
