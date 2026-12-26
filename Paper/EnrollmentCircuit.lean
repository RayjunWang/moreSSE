import Paper.WalkIndex
import Paper.SearchHypothesis

/-!
# Polynomial-size circuits for the exact enrollment sampler

The first half of the stored witness reads the first walk backwards and
exchanges the factors. The second half indexes the second walk forwards.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Enrollment
open scoped Classical

section
variable (p : Params) (r : Seed p) (m : Fin (p.h+1))

def segment : Fin p.lam :=
  if h : m.val < p.lam then ⟨p.lam-1-m.val,by omega⟩
  else ⟨m.val-p.lam,by have := p.h_succ; unfold Params.steps at this; omega⟩

def factorOf (u : Moves p) (i : Fin p.lam) :=
  ((Cursor.start p r).after u i.val).outputAt (u i)

theorem joined_factor :
    (word p r)[m.val]? =
      some (if m.val < p.lam then exchange (factorOf p r r.2.2.2.1 (segment p m))
        else factorOf p r r.2.2.2.2 (segment p m)) := by
  have hl : (leftRun p r).2.length = p.lam :=
    (walk_correct p _ _ _ _ _ 0 (by omega) (initial_bounded p r)).2.1
  have hlen : ((leftRun p r).2.reverse.map exchange).length = p.lam := by simp [hl]
  have left : (leftRun p r).2[(segment p m).val]? =
      some (factorOf p r r.2.2.2.1 (segment p m)) :=
    (Cursor.start p r).factor _ _
  have right : (rightRun p r).2[(segment p m).val]? =
      some (factorOf p r r.2.2.2.2 (segment p m)) :=
    (Cursor.start p r).factor _ _
  rw [word]
  by_cases h : m.val < p.lam
  · rw [if_pos h,List.getElem?_append_left (by omega),List.getElem?_map,
      List.getElem?_reverse (by omega), hl,
      show p.lam - 1 - m.val = (segment p m).val by rw [segment,dif_pos h],left]
    rfl
  · rw [if_neg h,List.getElem?_append_right (by omega),hlen,
      show m.val - p.lam = (segment p m).val by rw [segment,dif_neg h],right]

theorem witness_eq (s : Bool) :
    witness p r m s = if m.val < p.lam then
      factorOf p r r.2.2.2.1 (segment p m) (!s) else
      factorOf p r r.2.2.2.2 (segment p m) s := by
  obtain ⟨h,he⟩ := List.getElem?_eq_some_iff.mp (joined_factor p r m)
  unfold witness packFactors
  rw [he]
  split <;> rfl

end

variable {p : ℕ → Params} {A : ℕ → Type} {S : Ports A}
variable {r : ∀ n, A n → Seed (p n)}
variable (hp : Scale p) (hr : Gets S (keyBits p) r)
include hp hr

theorem Gets.word (m : ∀ n, Fin ((p n).h+1)) (s : ℕ → Bool) :
    Gets S (square p) (fun n x => witness (p n) (r n x) (m n) (s n)) := by
  let i := fun n => segment (p n) (m n)
  have a := atFactor hp hr hr.snd.snd.snd.fst i
  have b := atFactor hp hr hr.snd.snd.snd.snd i
  have u := via_iff.mp (a.item (fun n => !(s n)))
  have v := via_iff.mp (b.item s)
  apply (ite hp.narrow_square (Test.const (fun n => (m n).val < (p n).lam)) u v).congr
  intro n x
  exact (witness_eq (p n) (r n x) (m n) (s n)).symm

theorem Gets.witnessBits :
    Gets S (wordBits p) (fun n x => witness (p n) (r n x)) :=
  array (poly_fin (hp.h.add (poly_const 1))) fun m =>
    array (poly_const (Fintype.card Bool)) (Gets.word hp hr m)

theorem Gets.enrolled :
    Gets S (pairBits p) (fun n x => Endpoint.pair (p n) (r n x)) := by
  have a := via_iff.mp (Gets.endpoint hp hr hr.snd.snd.snd.fst)
  have b := via_iff.mp (Gets.endpoint hp hr hr.snd.snd.snd.snd)
  apply paired
  · apply array (poly_fin hp.d)
    intro i
    apply array (poly_fin hp.d)
    exact fun j => via_iff.mpr ((a.item i).item j)
  · apply array (poly_fin hp.d)
    intro i
    apply array (poly_fin hp.d)
    exact fun j => via_iff.mpr ((b.item i).item j)

omit hr in
theorem enrollment :
    Gets (raw (fun n => (p n).m)) (pair (pairBits p) (wordBits p))
      (fun n x =>
        let r := (Codec.seed (p n)).symm x
        (Endpoint.pair (p n) r,witness (p n) r)) := by
  have h := (Gets.input (raw (fun n => (p n).m))).deserialize (key_layout p)
  exact (h.enrolled hp).paired (h.witnessBits hp)

end SSEID.Circuit
end
