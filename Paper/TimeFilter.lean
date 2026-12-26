import Paper.TimeOrdinal

/-! # Counting the elements of a polynomial-time predicate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
open scoped Classical
variable {S : ∀ x, Fin (n x) → Prop}

def Filtered (Γ : View X) {n : X → ℕ} (S : ∀ x, Fin (n x) → Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, Fin (n (v y))},
    Index Δ i → Test Δ fun y => S (v y) (i y)

theorem Filtered.pull (p : Filtered Γ S) (v : Query Δ Γ) :
    Filtered Δ (fun y => S (v y)) := by
  intro Z Θ w i k
  exact p (v.comp w) k

theorem Filtered.count (p : Filtered Γ S) (r : Brief Γ n) :
    Brief Γ (fun x => tally (S x)) := by
  refine ⟨?_,r.short.mono fun x => ?_⟩
  · refine (r.sumFin (u:=fun x i => bit (S x i)) ?_).congr (fun x => ?_)
    · intro Y Δ v i c
      exact (p v c).can
    simp [bit,tally]
  · exact (card_filter_le ..).trans (by simp)

theorem Filtered.rank (p : Filtered Γ S) (r : Brief Γ n) {i : ∀ x, Fin (n x)}
    (q : Index Γ i) : Brief Γ (fun x => ordinal (S x) (i x)) := by
  refine Filtered.count (S:=fun x j => S x j ∧ j < i x) ?_ r
  intro Y Δ v j t
  exact (p v t).and (t.lt (q.pull v))

def Filtered.labels (p : Filtered Γ S) (r : Brief Γ n) :
    Labels Γ (fun x => Subtype (S x)) :=
  ⟨_,p.count r,fun x => numbering (S x)⟩

end WilliamsSSE.Paper.Fast
end
