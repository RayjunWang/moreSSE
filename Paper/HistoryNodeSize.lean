import Paper.HistoryOperations
import Paper.HistoryAppend

/-!
# No extra cost premise for logging a live or silent slot
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {X A B : ℕ → Type} {p : ℕ → Params} {S : Ports X}
variable {Q : Ports A} {R : Ports B} {j : ℕ → ℕ}
variable {w : ∀ n, X n → A n × Buffer (p n) (A n) (B n) (j n)}
variable {V : ∀ n, X n → Plan (p n) (A n)}

theorem buffer_narrow (hp : Scale p) (hq : Narrow Q) (hr : Fair R) (hj : Poly j) :
    Narrow (buffer p Q R j) :=
  (fair_narrow hr).duo ((row_narrow hp hq).opt.arr (poly_fin (hj.add (poly_const 1))))

theorem recorded_node (hp : Scale p) (hq : Narrow Q) (hr : Fair R) (hj : Poly j)
    (h : ReadsPlan S p Q V) (hw : Gets S (state p Q R j) w) :
    ReadsNode S p (state p Q R j)
      (fun n x => liveNode (recorded (V n x) (B n) (j n)) (w n x)) := by
  have i : Easy S S := Easy.given fun _ => Set.Subset.rfl
  have a := h.node i hw.fst
  constructor
  · exact a.string.congr (fun _ _ => (header _ _).symm)
  · intro T e m hm
    simp only [ask]
    exact a.ask e hm
  · intro T e m y hm hy
    simp only [effect]
    exact (a.next e hm hy).paired (Gets.ite (buffer_narrow hp hq hr hj)
      ((h.enable i hw.fst).during e)
      (skip_gates hp hq hj (hw.during e))
      (receive_gates hp hq hj (hw.during e) (a.string.during e) hm hy))

theorem recorded_plan (hp : Scale p) (hq : Narrow Q) (hr : Fair R) (hj : Poly j)
    (h : ReadsPlan S p Q V) :
    ReadsPlan S p (state p Q R j) (fun n x => recorded (V n x) (B n) (j n)) := by
  constructor
  · intro T e w hw
    simp only [enable]
    exact h.enable e hw.fst
  · intro T e w hw
    simp only [silence]
    exact Gets.ite (state_narrow hp hq hr hj) (h.enable e hw.fst)
      ((h.skip e hw.fst).paired (skip_gates hp hq hj hw)) hw
  · intro T e w hw
    exact recorded_node hp hq hr hj (h.during e) hw

end SSEID.Circuit.History
end
