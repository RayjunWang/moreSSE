import Paper.Transvections
import Paper.Scan

/-!
# Enrollment as a state machine indexed by a public time

All random fields are drawn in advance. The list and state descriptions
give identical endpoints and factors at every actual step.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Enrollment
open scoped Classical

structure Cursor (p : Params) where
  state : State p.d
  odd : state.odd
  prev : Option (Move p.d)

namespace Cursor
variable {p : Params} {t : ℕ} (y : Cursor p)
def start (p : Params) (r : Seed p) : Cursor p :=
  ⟨initial p r,initial_odd p r,none⟩

def chosen (u : Field p.g) : Move p.d :=
  y.state.pick p y.odd y.prev u

theorem eligible (u : Field p.g) : y.state.eligible (y.chosen u) :=
  (y.state.pick_spec p y.odd y.prev u).1

def tick (u : Field p.g) (x : Cursor p) : Cursor p :=
  ⟨x.state.update (x.chosen u), x.odd.after (x.eligible u), some (x.chosen u)⟩

def outputAt (u : Field p.g) := y.state.factors (y.chosen u) p.scale

def after (c : Fin t → Field p.g) (j : ℕ) := run tick (takeAt 0 c) y j
def follow (c : Fin t → Field p.g) := walk p t y.state y.odd y.prev c

theorem bounded {a : ℕ} (hy : Bounded p a y.state) (c : Fin t → Field p.g) (i : ℕ) :
    Bounded p (a+i) (y.after c i).state := by
  induction i with
  | zero => exact hy
  | succ i ih => exact ih.update ((y.after c i).eligible (takeAt 0 c i))

theorem shift (c : Fin (t+1) → Field p.g) (j : ℕ) :
    y.after c (j+1) = (tick (c 0) y).after (fun i => c i.succ) j := by
  have he : (fun i => takeAt (0 : Field p.g) c (i+1)) =
      takeAt 0 (fun i : Fin t => c i.succ) := by
    funext i
    unfold takeAt
    by_cases h : i < t
    · rw [dif_pos (Nat.succ_lt_succ h),dif_pos h]
      rfl
    · rw [dif_neg (by omega),dif_neg h]
  rw [after,after,run_succ,he]
  have hz : takeAt 0 c 0 = c 0 := by simp [takeAt]
  rw [hz]

theorem finish (c : Fin t → Field p.g) :
    (y.follow c).1 = (y.after c t).state := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
    rw [shift]
    exact ih (tick (c 0) y) (fun i => c i.succ)

theorem factor (c : Fin t → Field p.g) (i : Fin t) :
    (y.follow c).2[i.val]? = some ((y.after c i.val).outputAt (c i)) := by
  induction t generalizing y with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rw [Fin.val_succ,shift]
      exact ih (tick (c 0) y) (fun i => c i.succ) j

theorem run_bounded (p : Params) (r : Seed p) (c : Moves p) (i : ℕ) :
    Bounded p i ((start p r).after c i).state := by
  simpa only [zero_add] using (start p r).bounded (initial_bounded p r) c i

end Cursor

def cursorBits (p : ℕ → Params) : Ports (fun n => Cursor (p n)) :=
  via (pair (stateBits p) (lastMove p)) (fun _ x => (x.state,x.prev))
def movesBits (p : ℕ → Params) := tape (fun n => (p n).lam) (finBits (fun n => (p n).g))

variable {A : ℕ → Type} {p : ℕ → Params} {S : Ports A}
variable {r : ∀ n, A n → Seed (p n)} {u : ∀ n, A n → Moves (p n)}
variable (hp : Scale p) (hr : Gets S (keyBits p) r) (hu : Gets S (movesBits p) u)
include hp hr hu

theorem Gets.cursor {j : ℕ → ℕ} (hj : ∀ n, j n ≤ (p n).lam) :
    Gets S (cursorBits p) (fun n x => (Cursor.start (p n) (r n x)).after (u n x) (j n)) := by
  let F := fun n i (x : A n) => (Cursor.start (p n) (r n x)).after (u n x) i
  apply unroll F (hp.lam.of_bound hj)
  · exact via_iff.mpr ((hr.initialState hp).paired (fixed _))
  · intro i hi
    have h := via_iff.mp (prev (S:=S) (Q:=cursorBits p) (f:=F) (i:=i))
    have he := h.fst.selectMove hp (fun n => (hi n).trans (hj n))
      (fun n x => Cursor.run_bounded _ _ _ _) h.snd (fun n x => (F n (i n) x).odd)
      ((hu.take (fun _ => 0) i).reuse)
    exact via_iff.mpr ((h.fst.afterMove hp he).paired (he.toPrevious hp))

theorem Gets.atFactor (i : ∀ n, Fin (p n).lam) :
    Gets S (pairOfFactors p) (fun n x =>
      ((Cursor.start (p n) (r n x)).after (u n x) (i n).val).outputAt (u n x (i n))) := by
  let y n (x : A n) := (Cursor.start (p n) (r n x)).after (u n x) (i n).val
  have h := via_iff.mp (Gets.cursor hp hr hu (j:=fun n => (i n).val)
    (fun n => (i n).isLt.le))
  have he := h.fst.selectMove hp (j:=fun n => (i n).val) (fun n => (i n).isLt.le)
    (fun n x => Cursor.run_bounded _ _ _ _) h.snd (fun n x => (y n x).odd) (hu.item i)
  exact h.fst.stepFactors hp he (j:=fun n => (i n).val) (fun n => (i n).isLt)
    (fun n x => Cursor.run_bounded _ _ _ _) (fun n x => (y n x).eligible _)

theorem Gets.endpoint :
    Gets S (Circuit.naturalSquare p) (fun n x =>
      natural (((Cursor.start (p n) (r n x)).follow (u n x)).1.mat (p n).scale)) := by
  simp only [Cursor.finish]
  have h := via_iff.mp (Gets.cursor hp hr hu (j:=fun n => (p n).lam) (fun _ => le_rfl))
  exact (h.fst.mat hp).naturalSquare hp (fun n x =>
    ((Cursor.run_bounded _ _ _ _).mat le_rfl).unsigned)

end SSEID.Circuit
end
