import Paper.RowCorrection
import Paper.RowKR
import Paper.RowPivotTest

/-! # Signed words with a complete log of measurements -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
open scoped Fin.CommRing Fin.NatCast

structure Gauge (k : ℕ) (T : Type) where
  reads : ∀ {m n}, Rect m n → Rect n m → T → Prop
  digit : T → Fin (k+1)
  value : ∀ {m n} (P : Rect m n) (Q : Rect n m) (t : T), reads P Q t →
    atLevel k ((SG.rule (k+1)).cost P Q) = digit t

variable {T : Type} (g : Gauge k T) (A : Rect n n)

inductive Trace {k : ℕ} {T : Type} (g : Gauge k T) {n : ℕ} (A : Rect n n) :
    ∀ {m : ℕ}, Rect m m → Rect m n → List (ℕ × T) → Prop
  | one (R S : Rect n n) {t : T} :
      R = 1 → Regular R S → g.reads R S t → A = S*R → Trace g A (R*S) R [(n,t)]
  | cons {m l : ℕ} (R : Rect m l) (S : Rect l m) {U : Rect l n} {t : T} {log : List (ℕ × T)} :
      Regular R S → g.reads R S t → Trace g A (S*R) U log → Trace g A (R*S) (R*U) ((m,t)::log)

def total (log : List (ℕ × T)) : Fin (k+1) := (log.map fun t => g.digit t.2).sum

variable {g A} {X : Rect m m} {U : Rect m n} {log : List (ℕ × T)}

theorem Trace.chain (w : Trace g A X U log) :
    ∃ z, Chain (SG.rule (k+1)) X A U z ∧ atLevel k z = total g log := by
  induction w with
  | @one R S t _ _ a e =>
    exact ⟨_,Chain.step rfl e,by simpa [total] using g.value R S t a⟩
  | @cons m l R S V t xs _ a _ ih =>
    obtain ⟨z,y,b⟩ := ih
    exact ⟨_,Chain.cons R S y,by rw [map_add,g.value R S t a,b]; rfl⟩

abbrev Triple := ℤ × ℤ × ℤ

def two : Gauge 1 Triple where
  reads R S t := (krA R S,krB R S,krC R S) = t
  digit t := ((t.1 + t.2.1 + t.2.2 : ℤ) : Fin 2)
  value R S t h := by
    subst t
    exact (read_rule (k := 1) (le_refl 2) R S).symm.trans (kim_roush le_rfl R S)

def three : Gauge 2 ℤ where
  reads R S t := threeSum R S % 3 = t
  digit t := (t : Fin 3)
  value R S t h := by
    subst t
    rw [← read_rule (k := 2) (le_refl 3),signed_three]
    change (threeSum R S : ZMod 3) = ((threeSum R S % 3 : ℤ) : ZMod 3)
    rw [ZMod.intCast_eq_intCast_iff']
    norm_num

end WilliamsSSE.Paper.RowTest
end
