import Paper.AffineRecovery

/-! # Effective validation of a proposed addition table -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}
variable {G : Type} [AddCommGroup G] {F : List (List ℕ)}
open SelfAction (line read_line Report)
open Primrec
variable {α : Type} [Primcodable α] {a u v : α → ℕ} {t : α → Table}
    {f : α → List ℕ} {w : α → List (List ℕ)}

theorem plus_prim (ht : Primrec t) (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun x => plus (t x) (u x) (v x)) :=
  (list_getD 0).comp ((list_getD []).comp (snd.comp (snd.comp ht)) hu) hv

theorem law_prim (ha : Primrec a) (ht : Primrec t) :
    PrimrecPred (fun x => GroupLaw (a x) (t x)) := by
  unfold GroupLaw
  refine (nat_lt.comp (fst.comp ht) ha).and (PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_))
  · apply primAll ha
    have z : Primrec (fun x : α × ℕ => t x.1) := ht.comp fst
    have b := (list_getD 0).comp (fst.comp (snd.comp z)) snd
    exact (nat_lt.comp b (ha.comp fst)).and
      ((Primrec.eq.comp (plus_prim z (fst.comp z) snd) snd).and
        (Primrec.eq.comp (plus_prim z b snd) (fst.comp z)))
  · apply primAll ha
    apply primAll (ha.comp fst)
    have e : Primrec (fun x : (α × ℕ) × ℕ => x.1.1) := fst.comp fst
    have z := ht.comp e
    have r := plus_prim z (snd.comp fst) snd
    exact (nat_lt.comp r (ha.comp e)).and (Primrec.eq.comp r (plus_prim z snd (snd.comp fst)))
  apply primAll ha
  apply primAll (ha.comp fst)
  apply primAll (ha.comp (fst.comp fst))
  have e : Primrec (fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.1) := fst.comp (fst.comp fst)
  have z := ht.comp e
  have i : Primrec (fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.2) := snd.comp (fst.comp fst)
  exact Primrec.eq.comp (plus_prim z (plus_prim z i (snd.comp fst)) snd)
    (plus_prim z i (plus_prim z (snd.comp fst) snd))

theorem compatible_prim (ha : Primrec a) (ht : Primrec t) (hf : Primrec f) :
    PrimrecPred (fun x => Compatible (a x) (t x) (f x)) := by
  unfold Compatible
  apply primAll ha
  apply primAll (ha.comp fst)
  apply primAll (ha.comp (fst.comp fst))
  apply primAll (ha.comp (fst.comp (fst.comp fst)))
  let D := (((α × ℕ) × ℕ) × ℕ) × ℕ
  have e : Primrec (fun x : D => x.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have i : Primrec (fun x : D => x.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
  have j : Primrec (fun x : D => x.1.1.2) := snd.comp (fst.comp fst)
  have u : Primrec (fun x : D => x.1.2) := snd.comp fst
  have v : Primrec (fun x : D => x.2) := snd
  have z := ht.comp e
  have r := hf.comp e
  have h := Primrec.eq.comp (plus_prim z i j) (plus_prim z u v)
  have p := Primrec.eq.comp
    (plus_prim z ((list_getD 0).comp r i) ((list_getD 0).comp r j))
    (plus_prim z ((list_getD 0).comp r u) ((list_getD 0).comp r v))
  exact (h.not.or p).of_eq fun _ => or_iff_not_imp_left.trans (by rw [not_not])

end WilliamsSSE.Paper.AffineLabels
end
