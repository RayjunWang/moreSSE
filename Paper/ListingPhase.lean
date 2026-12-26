import Paper.ListingReturn

/-! # Checking phase labels and the marked count of a return -/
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

theorem width_prim (ha : Primrec a) (hu : Primrec u) (hb : Primrec b) :
    PrimrecPred (fun x => ∀ i, labels (a x) (u x) i < b x) := by
  have r : PrimrecPred (fun x => ∀ i < a x, (u x).getD i 0 < b x) :=
    primAll (P:=fun x i => (u x).getD i 0 < b x) ha
      (nat_lt.comp ((list_getD 0).comp (hu.comp fst) snd) (hb.comp fst))
  exact r.of_eq fun x => nat_fin _ _

theorem phase_prim (ha : Primrec a) (hp : Effective P) (hu : Primrec u) (hb : Primrec b) :
    PrimrecPred (fun x => Phases (labels (a x) (u x)) (P x) (b x)) := by
  obtain ⟨g,t,e⟩ := hp
  have r : PrimrecPred (fun x => ∀ i < a x, ∀ j < a x, g ((x,i),j) = 0 ∨
      (u x).getD j 0 = ((u x).getD i 0 + 1) % b x) := by
    apply primAll ha
    apply primAll (ha.comp fst)
    have f : Primrec (fun t : (α × ℕ) × ℕ => t.1.1) := fst.comp fst
    have h := (list_getD 0).comp (hu.comp f) (snd.comp fst)
    exact (Primrec.eq.comp t (Primrec.const 0)).or
      (Primrec.eq.comp ((list_getD 0).comp (hu.comp f) snd)
        (nat_mod.comp (succ.comp h) (hb.comp f)))
  refine ((nat_lt.comp (Primrec.const 0) hb).and ((width_prim ha hu hb).and r)).of_eq ?_
  intro x
  constructor
  · rintro ⟨h,c,v⟩
    exact ⟨h,c,fun i j t => (v _ i.isLt _ j.isLt).resolve_left
      fun z => t ((e x i j).symm.trans z)⟩
  intro c
  exact ⟨c.positive,c.small,fun i p j q => or_iff_not_imp_left.mpr fun t =>
    c.follows ⟨i,p⟩ ⟨j,q⟩ (fun v => t ((e x ⟨i,p⟩ ⟨j,q⟩).trans v))⟩

theorem single_semi : Verifiable Single := by
  intro α _ a b P ha hp hb
  have q := (Primrec.eq.comp ha (Primrec.const 0)).and (nat_le.comp (Primrec.const 1) hb)
  refine (Semi.of_prim q).or ?_
  let R (x : α) (z : Code) :=
    Phases (labels (a x) z.2) (P x) z.1 ∧ AtBlock Small ((P x)^z.1) z.2 0 (b x)
  apply Semi.exists_of (R:=R)
  have g := ha.comp (fst (β:=Code))
  have d := hp.comp (fst (β:=Code))
  exact (Semi.of_prim (phase_prim g d (snd.comp snd) (fst.comp snd))).and
    (block_semi small_semi g (Effective.pow g d (fst.comp snd)) (snd.comp snd)
      (Primrec.const 0) (hb.comp fst))

end WilliamsSSE.Paper.Listing
end
