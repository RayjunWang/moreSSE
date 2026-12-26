import Paper.SelfComplete

/-! # Uniform semidecision for a single permutation table -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SelfAction
open Williams Williams.PositiveDelay Williams.Components Matrix _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Linear (Lifts natural_iff postpone concat)
variable {m n p k l j q i N b d K : ℕ} {A : Mat m m} {B : Mat n n}
  {U V W Y : Mat m m} {X Z : Matrix (Fin m) (Fin m) ℤ} {E : Type}
open Listing (Ticket row asMark Roster)
open Checks
variable {L : List Ticket} {t t' : Ticket} {f : List ℕ} {F : List (List ℕ)}
open Primrec
variable {α β : Type} [Primcodable α] [Primcodable β]
  {a b₀ c e j₀ : α → ℕ} {P Q R : Family a a}
  {u v w : α → List ℕ} {T : α → List (List ℕ)} {H : α → List Ticket}
  {p₀ q₀ : α → Ticket}

theorem rejects_semi (ha : Primrec a) (hu : Effective P) (hv : Effective Q)
    (hk : Primrec b₀) (h : Primrec p₀) (g : Primrec q₀) :
    Semi (fun x => rejects (P x) (Q x) (b₀ x) (p₀ x) (q₀ x)) :=
  Listing.distinguish (fst.comp (fst.comp h)) (fst.comp (fst.comp g))
    (nat_add.comp (fst.comp (snd.comp g)) (nat_add.comp (fst.comp (snd.comp h)) hk))
    (Effective.code (fst.comp h)) (Effective.code (fst.comp g))
    (Effective.mul ha (Effective.mul ha (Listing.last_eff ha h) hv) (Listing.first_eff a g))
    (Effective.mul ha (Listing.last_eff ha g) (Effective.mul ha hu (Listing.first_eff a h)))

theorem displays_semi (ha : Primrec a) (he : Primrec e) (hz : Primrec H)
    (hu : Effective P) (hv : Effective Q) (hk : Primrec b₀) (hf : Primrec w) :
    Semi (fun x => displays (e x) (H x) (P x) (Q x) (b₀ x) (w x)) := by
  unfold displays
  refine (Semi.of_prim (Primrec.eq.comp (list_length.comp hf) he)).and ?_
  apply Semi.all he
  apply Semi.all (he.comp fst)
  have r : Primrec (fun x : (α × ℕ) × ℕ => x.1.1) := fst.comp fst
  exact (Semi.of_prim (Primrec.eq.comp ((list_getD 0).comp (hf.comp r) (snd.comp fst)) snd)).or
    (rejects_semi (ha.comp r) (hu.comp r) (hv.comp r) (hk.comp r)
      ((list_getD default).comp (hz.comp r) (snd.comp fst))
      ((list_getD default).comp (hz.comp r) snd))

theorem witness_semi (ha : Primrec a) (hp : Effective P) (he : Primrec e)
    (hz : Primrec H) (hf : Primrec w) :
    Semi (fun x => witnessed (P x) (e x) (H x) (w x)) := by
  unfold witnessed
  apply Semi.exists_of
  apply Semi.exists_of
  apply Semi.exists_of
  have r : Primrec (fun x : ((α × ℕ) × List ℕ) × List ℕ => x.1.1.1) := fst.comp (fst.comp fst)
  have g := ha.comp r
  have b := hp.comp r
  have k : Primrec (fun x : ((α × ℕ) × List ℕ) × List ℕ => x.1.1.2) := snd.comp (fst.comp fst)
  have u := Effective.rect (fun x => a x.1.1.1) g (snd.comp fst)
  have v := Effective.rect (fun x => a x.1.1.1) g snd
  exact (Semi.of_prim (effective_lag g g k b b u v)).and
    (displays_semi g (he.comp r) (hz.comp r) u v k (hf.comp r))

end WilliamsSSE.Paper.SelfAction
end
