import Paper.StripStage
import Paper.ConeBasis

/-! # Inductive bounds for replacing one layer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Layered
variable {D : Diagram I A B k} (f : Layered D) {c : ℕ}


structure Upper (d c : ℕ) : Prop where
  cost_le : cost A B k ≤ c
  count : Fintype.card (Subtype (f.doneBy d)) ≤ c
  size : ∀ ⦃i j⦄, f.ready d j → D.R i j ≤ c ∧ D.S i j ≤ c

theorem start : f.Upper 0 (cost A B k) := by
  constructor
  · exact le_rfl
  · apply le_trans _ f.count
    simp [weight,doneBy,Fintype.card_subtype]
  · intro i j t
    by_cases p : (D.R+D.S) i j = 0
    · simp [Matrix.add_apply] at p
      simp [p]
    have q := t.2.resolve_right (Nat.not_lt_zero _)
    exact f.small ((f.next (Nat.pos_of_ne_zero p)).paid (f.live i) t.1 q)

theorem ready_le (h : f.Upper d c) : Fintype.card (Subtype (f.ready d)) ≤ c := by
  apply le_trans _ h.count
  exact Fintype.card_le_of_injective
    (fun v : Subtype (f.ready d) => (⟨v.val,v.property.2⟩ : Subtype (f.doneBy d)))
    (by intro x y e; exact Subtype.ext (congrArg (Subtype.val : Subtype (f.doneBy d) → I) e))

theorem grow {i : I} (p : f.ready d i) : f.ready (d+1) i :=
  ⟨p.1,p.2.imp_right Nat.lt_succ_of_lt⟩

theorem fallback {i : I} (p : ¬ f.group d i) (q : f.doneBy (d+1) i) : f.doneBy d i := by
  by_cases h : Core (f.tag i)
  · exact .inl h
  have e : f.height i ≠ d := fun x => p ⟨h,x⟩
  exact .inr (lt_of_le_of_ne (Nat.le_of_lt_succ (q.resolve_left h)) e)

abbrev Row (d : ℕ) := Subtype (f.ready d)
abbrev Batch (d : ℕ) := Subtype (f.group d)

def columnCap (c : ℕ) := Cone.cap (2*c) c c
def layerCap (k c : ℕ) := (16*(k+1)) * (columnCap c + 1)^(2*c)
def enlarge (k c : ℕ) := c + layerCap k c + columnCap c

def key (v : I) : Tag × Fin (k+1) := (f.tag v,⟨D.level v,Nat.lt_succ_of_le (D.bound v)⟩)

structure Patch (d c : ℕ) (T : Type) [Fintype T] where
  index : T → f.Batch d
  bound : Fintype.card T ≤ layerCap k c
  coeff : Rect T I
  matched : ∀ ⦃t i⦄, 0 < coeff t i → f.group d i ∧ f.key i = f.key (index t).val
  top : Rect I T
  bot : Rect I T
  small : ∀ i t, top i t ≤ columnCap c ∧ bot i t ≤ columnCap c
  front : ∀ ⦃i t⦄, 0 < top i t → 0 < D.R i (index t).val
  rear : ∀ ⦃i t⦄, 0 < bot i t → 0 < D.S i (index t).val
  equal : D.R * bot = D.S * top
  restores : ∀ i j, f.group d j →
    (top * coeff) i j = D.R i j ∧ (bot * coeff) i j = D.S i j

end Layered

end WilliamsSSE.Paper.Strip
end
