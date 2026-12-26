import Paper.ListingRoster

/-! # Verifying inequivalence of the prescribed marked arrows -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Listing
open Williams Williams.Components Primrec Checks
open Signed (Mat)
open Relation
variable {α β : Type} [Primcodable α] [Primcodable β]
  {N m n r k d i j : ℕ} {A : Mat m m}
  {v x y z w : List ℕ}

variable {a b c f l j₀ : α → ℕ} {P : Family a a}
  {X Y : (x : α) → SG.Vector (b x)}
  {u v₀ w₀ : α → List ℕ} {T : α → List (List ℕ)}

open Corners
open WilliamsSSE.Paper.Joint (Count)
variable {I : Type} [Fintype I] [DecidableEq I] {B : Matrix I I ℕ}

open WilliamsSSE.Paper.Joint (Mark tagged Same)
open Actions (compose)

variable {L : List Ticket} {p q : Ticket}

variable {p₀ q₀ : α → Ticket} {Z : α → List Ticket}

theorem first_eff (a : α → ℕ) (h : Primrec p₀) :
    Effective (m:=a) (n:=fun x => (p₀ x).1.1) (fun x => first (a x) (p₀ x)) :=
  Effective.rect a (fst.comp (fst.comp h)) (fst.comp (snd.comp (snd.comp h)))

theorem last_eff (ha : Primrec a) (h : Primrec p₀) :
    Effective (m:=fun x => (p₀ x).1.1) (n:=a) (fun x => last (a x) (p₀ x)) :=
  Effective.rect _ ha (snd.comp (snd.comp (snd.comp h)))

theorem good_semi (ha : Primrec a) (hp : Effective P) (h : Primrec p₀) :
    Semi (fun x => good (P x) (p₀ x)) := by
  have s := fst.comp (fst.comp h)
  have t := Effective.code (fst.comp h)
  exact (semi_recurrent s t).and (Semi.of_prim (effective_lag ha s (fst.comp (snd.comp h))
    hp t (first_eff _ h) (last_eff ha h)))

theorem distinguish : RecFailures :=
  Corners.recFailures (Tables.recognizes (SG.complete (SG.reduction Timing.primitive_realization)))

theorem different_semi (ha : Primrec a) (h : Primrec p₀) (v : Primrec q₀) :
    Semi (fun x => different (a x) (p₀ x) (q₀ x)) :=
  distinguish (fst.comp (fst.comp h)) (fst.comp (fst.comp v))
    (nat_add.comp (fst.comp (snd.comp v)) (fst.comp (snd.comp h)))
    (Effective.code (fst.comp h)) (Effective.code (fst.comp v))
    (Effective.mul ha (last_eff ha h) (first_eff a v))
    (Effective.mul ha (last_eff ha v) (first_eff a h))

theorem roster_semi (ha : Primrec a) (hp : Effective P) (hb : Primrec b) (hz : Primrec Z) :
    Semi (fun x => Roster (P x) (b x) (Z x)) := by
  unfold Roster
  refine (total_semi ha hp hb).and (Semi.and ?_ ?_)
  · apply Semi.all hb
    exact good_semi (ha.comp fst) (hp.comp fst) ((list_getD default).comp (hz.comp fst) snd)
  apply Semi.all hb
  apply Semi.all (hb.comp fst)
  have e : Primrec (fun t : (α × ℕ) × ℕ => t.1.1) := fst.comp fst
  exact (Semi.of_prim (Primrec.eq.comp (snd.comp fst) snd)).or
    (different_semi (ha.comp e) ((list_getD default).comp (hz.comp e) (snd.comp fst))
      ((list_getD default).comp (hz.comp e) snd))

end WilliamsSSE.Paper.Listing
end
