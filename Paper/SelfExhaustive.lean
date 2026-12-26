import Paper.SelfDisplayed

/-! # Testing a finite family of proposed rows against all lag pairs -/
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

theorem some_row [Inhabited β] {L : α → List β} {R : α → β → Prop}
    (h : Primrec L) (g : Semi (fun x : α × β => R x.1 x.2)) :
    Semi (fun x => ∃ y ∈ L x, R x y) := by
  let test (x : α) (i : ℕ) := i < (L x).length ∧ R x ((L x).getD i default)
  have d : Semi (fun x : α × ℕ => test x.1 x.2) :=
    (Semi.of_prim (nat_lt.comp snd (list_length.comp (h.comp fst)))).and
      (g.comp (pair fst ((list_getD default).comp (h.comp fst) snd)))
  refine (Semi.exists_of (R:=test) d).of_eq ?_
  intro x
  constructor
  · rintro ⟨i,hi,r⟩
    refine ⟨_,?_,r⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  rintro ⟨y,hy,r⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
  exact ⟨i,hi,by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]; exact r⟩

theorem covers_semi (ha : Primrec a) (hp : Effective P) (he : Primrec e)
    (hz : Primrec H) (ht : Primrec T) (hd : Primrec b₀) :
    Semi (fun x => covers (P x) (e x) (H x) (T x) (b₀ x)) := by
  have lim := effective_limit ha ha hd hp hp
  have l := BoxSearch.lists_prim.comp (lim.flat ha ha)
  unfold covers
  apply Semi.listAll l
  apply Semi.listAll (l.comp fst)
  have r : Primrec (fun x : (α × List ℕ) × List ℕ => x.1.1) := fst.comp fst
  have g := ha.comp r
  have b := hp.comp r
  have k := (nat_add.comp hd (nat_add.comp hd hd)).comp r
  have u := Effective.rect (fun x => a x.1.1) g (snd.comp fst)
  have v := Effective.rect (fun x => a x.1.1) g snd
  refine (Semi.of_prim (effective_lag g g k b b u v).not).or ?_
  apply some_row (ht.comp r)
  exact displays_semi (g.comp fst) ((he.comp r).comp fst) ((hz.comp r).comp fst)
    (u.comp fst) (v.comp fst) (k.comp fst) snd

end WilliamsSSE.Paper.SelfAction
end
