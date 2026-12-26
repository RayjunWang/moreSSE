import Paper.SelfExhaustive

/-! # The finite threshold is primitive recursive in the matrix and number of marks -/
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

def cutoff (c : Code) (K : ℕ) := threshold c.1 K (Linear.sizes (c,c))

theorem cutoff_prim {u : α → Code} (hu : Primrec u) (he : Primrec e) :
    Primrec (fun x => cutoff (u x) (e x)) := by
  have hm := fst.comp hu
  have z := Linear.sizes_prim.comp (pair hu hu)
  have q := fst.comp z
  have c := fst.comp (snd.comp z)
  have d := snd.comp (snd.comp z)
  have k := nat_mul.comp (Arithmetic.exp_prim.comp (Primrec.const 2) hm)
    (Arithmetic.exp_prim.comp he he)
  have y := Linear.grow_prim hm (Linear.radius_prim hm d k) d
  have g := nat_mul.comp q (Linear.time_prim hm c y)
  exact nat_add.comp (nat_add.comp g g) (nat_mul.comp q y)

abbrev Report := Code × ℕ × List Ticket × List (List ℕ)

def Cert (a : Code) (w : Report) :=
  Related (a,w.1) ∧ Recurrent (decode w.1).2 ∧
    Roster (decode w.1).2 w.2.1 w.2.2.1 ∧
    (∀ f ∈ w.2.2.2, witnessed (decode w.1).2 w.2.1 w.2.2.1 f) ∧
    covers (decode w.1).2 w.2.1 w.2.2.1 w.2.2.2 (cutoff w.1 w.2.1)

theorem cert_semi : Semi (fun x : Code × Report => Cert x.1 x.2) := by
  have u : Primrec (fun x : Code × Report => x.2.1) := fst.comp snd
  have a := fst.comp u
  have p := Effective.code u
  have k : Primrec (fun x : Code × Report => x.2.2.1) := fst.comp (snd.comp snd)
  have z : Primrec (fun x : Code × Report => x.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have t : Primrec (fun x : Code × Report => x.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  refine (semi_yes.comp (pair fst u)).and ((semi_recurrent a p).and
    ((Listing.roster_semi a p k z).and (Semi.and ?_ (covers_semi a p k z t (cutoff_prim u k)))))
  apply Semi.listAll t
  exact witness_semi (a.comp fst) (p.comp fst) (k.comp fst) (z.comp fst) snd

end WilliamsSSE.Paper.SelfAction
end
