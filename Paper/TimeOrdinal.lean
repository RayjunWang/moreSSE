import Paper.TimeScalar

/-! # Enumeration by the number of preceding members -/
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

section
variable {m : ℕ} (P : Fin m → Prop)

def tally := (univ.filter P).card

def ordinal (i : Fin m) := tally fun j => P j ∧ j < i

theorem tally_lt {Q R : Fin m → Prop} (h : ∀ j, Q j → R j)
    (i : Fin m) (a : R i) (b : ¬ Q i) : tally Q < tally R := by
  unfold tally
  apply Finset.card_lt_card
  constructor
  · exact fun j g => mem_filter.mpr ⟨mem_univ _,h j (mem_filter.mp g).2⟩
  · exact fun v => b (mem_filter.mp (v (mem_filter.mpr ⟨mem_univ _,a⟩))).2

theorem ordinal_lt (i : Subtype P) : ordinal P i.val < tally P :=
  tally_lt (Q:=fun j => P j ∧ j < i.val) (fun _ h => h.1) i.val i.property
    (fun e => (lt_irrefl _) e.2)

theorem ordinal_strict {i j : Subtype P} (e : i.val < j.val) :
    ordinal P i.val < ordinal P j.val :=
  tally_lt (Q:=fun k => P k ∧ k < i.val) (R:=fun k => P k ∧ k < j.val)
    (fun _ h => ⟨h.1,h.2.trans e⟩) i.val ⟨i.property,e⟩ (fun t => (lt_irrefl _) t.2)

def numbering : Subtype P ≃ Fin (tally P) :=
  Equiv.ofBijective (fun i => ⟨ordinal P i.val,ordinal_lt P i⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [Fintype.card_subtype,Fintype.card_fin];rfl⟩
    intro i j h
    have e : ordinal P i.val=ordinal P j.val := congrArg Fin.val h
    rcases lt_trichotomy i.val j.val with z|z|z
    · exact ((ordinal_strict P z).ne e).elim
    · exact Subtype.ext z
    · exact ((ordinal_strict P z).ne e.symm).elim)

end

end WilliamsSSE.Paper.Fast
end
