import Paper.NamedTablePrice

/-! # Repeating input words may contain redundant copies of a shorter word -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]
open scoped Fin.CommRing Fin.NatCast

/-- Each entry is a vertex and the number of its outgoing edge to the next vertex. -/
abbrev Repetition (m : ℕ) := Σ k : ℕ, Signal (k+1) m

def Spells (w : Repetition m) (x : Exact d A) :=
  ∀ j : ℤ, w.2 (j:Fin (w.1+1))=x.val.val (j:Fin d)

theorem Spells.period {w : Repetition m} {x : Exact d A}
    (h : Spells w x) : d ∣ w.1+1 := by
  have r (i : ℕ) : w.2 (i:Fin (w.1+1))=x.val.val (i:Fin d) := by
    simpa only [Int.cast_natCast] using h i
  apply Fin.natCast_eq_zero.mp
  apply x.property
  intro i
  have g := r (i.val + (w.1+1))
  have t := r i.val
  rw [Nat.cast_add,Fin.natCast_self,add_zero,Nat.cast_add,Fin.cast_val_eq_self] at g
  rw [Fin.cast_val_eq_self] at t
  exact g.symm.trans t

theorem aligned {l : ℕ} [NeZero l] (h : d ∣ l) (z : ℤ) :
    ((z:Fin l).val : Fin d) = z := by
  let j := (z:Fin l).val
  have e : (l:ℤ) ∣ (j:ℤ)-z := by
    rw [← CharP.intCast_eq_zero_iff (Fin l),Int.cast_sub,Int.cast_natCast]
    exact sub_eq_zero.mpr (Fin.cast_val_eq_self _)
  have t := dvd_trans (show (d:ℤ) ∣ (l:ℤ) by exact_mod_cast h) e
  rw [← CharP.intCast_eq_zero_iff (Fin d),Int.cast_sub,Int.cast_natCast,sub_eq_zero] at t
  exact t

def spells (w : Repetition m) (x : Exact d A) :=
  decide (d ∣ w.1+1 ∧ ∀ i, w.2 i=x.val.val (i.val:Fin d))

theorem spells_iff (w : Repetition m) (x : Exact d A) : spells w x=true ↔ Spells w x := by
  rw [spells,decide_eq_true_eq]
  constructor
  · rintro ⟨e,g⟩ j
    rw [g,aligned e]
  intro h
  exact ⟨h.period,fun i => by simpa only [Int.cast_natCast,Fin.cast_val_eq_self] using h i.val⟩

end WilliamsSSE.Paper.Named
end
