import Paper.ListingProduct

/-! # Semidecision of the full product certificate -/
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

open Periods (fetch fetch_fin)

theorem internal_semi (ha : Primrec a) (hp : Effective P) (hu : Primrec u) :
    Semi (fun x => Internal (labels (a x) (u x)) (P x)) := by
  let Q (x : α) := ∀ i < a x, ∀ j < a x, (u x).getD i 0 ≠ (u x).getD j 0 ∨
    ∃ d : ℕ, fetch (P x ^ d) i j ≠ 0
  suffices h : Semi Q by
    refine h.of_eq fun x => ?_
    simp only [Q,nat_fin,fetch_fin,Internal,labels,ne_eq,or_iff_not_imp_left,not_not]
  unfold Q
  apply Semi.all ha
  apply Semi.all (ha.comp fst)
  have p : Primrec (fun t : (α × ℕ) × ℕ => t.1.1) := fst.comp fst
  have w := Primrec.eq.comp ((list_getD 0).comp (hu.comp p) (snd.comp fst))
    ((list_getD 0).comp (hu.comp p) snd)
  refine (Semi.of_prim w.not).or ?_
  let R (t : (α × ℕ) × ℕ) (d : ℕ) := fetch (P t.1.1 ^ d) t.1.2 t.2 ≠ 0
  have f : Primrec (fun t : ((α × ℕ) × ℕ) × ℕ => t.1.1.1) := fst.comp (fst.comp fst)
  have y := Effective.pow (ha.comp f) (hp.comp f) snd
  exact Semi.exists_of (R:=R) (Semi.of_prim
    (Primrec.eq.comp (fetch_prim (ha.comp f) (ha.comp f) y
      (snd.comp (fst.comp fst)) (snd.comp fst)) (Primrec.const 0)).not)

theorem factors_prim (hu : Primrec u) (hb : Primrec b) :
    Primrec (fun x => ∏ i ∈ Finset.range (b x), (u x).getD i 0) := by
  refine (Primrec.nat_rec' (h := fun x t => t.2 * (u x).getD t.1 0)
    hb (Primrec.const 1) (nat_mul.comp (snd.comp snd)
      ((list_getD 0).comp (hu.comp fst) (fst.comp snd))).to₂).of_eq ?_
  intro x
  induction b x with
  | zero => simp
  | succ n ih => simp only [Finset.prod_range_succ,ih]

theorem total_test (ha : Primrec a) (hp : Effective P) (hc : Primrec c)
    (hb : Primrec b) (hu : Primrec u) (hv : Primrec v₀) :
    Semi (fun x =>
      let g := labels (a x) (u x)
      Filtered g g (P x) ∧ Internal g (P x) ∧ (∀ j, g j < b x) ∧
      (∏ i ∈ Finset.range (b x), (v₀ x).getD i 0) = c x ∧
      ∀ i < b x, AtBlock Single (P x) (u x) i ((v₀ x).getD i 0)) := by
  have q := (Semi.of_prim (filtered_prim ha ha hu hu hp)).and (internal_semi ha hp hu)
  have t := Semi.of_prim ((width_prim ha hu hb).and (Primrec.eq.comp (factors_prim hv hb) hc))
  have v : Semi (fun x => ∀ i < b x, AtBlock Single (P x) (u x) i ((v₀ x).getD i 0)) := by
    apply Semi.all hb
    exact block_semi single_semi (ha.comp fst) (hp.comp fst) (hu.comp fst) snd
      ((list_getD 0).comp (hv.comp fst) snd)
  exact (q.and (t.and v)).of_eq fun _ => by simp only [and_assoc]

theorem total_semi : Verifiable Total := by
  intro α _ a c P ha hp hc
  unfold Total
  apply Semi.exists_of
  exact total_test (ha.comp fst) (hp.comp fst) (hc.comp fst) (fst.comp snd)
    (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))

end WilliamsSSE.Paper.Listing
end
