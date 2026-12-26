import Paper.ListingPaths

/-! # Semideciding an upper bound for the marked primitive count -/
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

theorem distinct_prim (hb : Primrec b) (hc : Primrec c) (ht : Primrec T) :
    PrimrecPred (fun x => separated (b x) (c x) (T x)) := by
  unfold separated
  apply primAll hc
  apply primAll (hc.comp fst)
  have p : Primrec (fun t : (α × ℕ) × ℕ => t.1.1) := fst.comp fst
  have u := (list_getD []).comp (ht.comp p) (snd.comp fst)
  have v := (list_getD []).comp (ht.comp p) snd
  exact primImp (Numeric.equal (hb.comp p) (.get _ u) (.get _ v)) (Primrec.eq.comp (snd.comp fst) snd)

theorem sample_semi (ha : Primrec a) (hp : Effective P) (hb : Primrec b)
    (hc : Primrec c) (ht : Primrec T) :
    Semi (fun x => Sample (P x) (b x) (c x) (T x)) := by
  refine (Semi.of_prim (distinct_prim hb hc ht)).and ?_
  apply Semi.all hc
  exact member_semi (ha.comp fst) (hp.comp fst) (hb.comp fst)
    ((list_getD []).comp (ht.comp fst) snd)

theorem index_semi (ha : Primrec a) (hp : Effective P) (hb : Primrec b)
    (hc : Primrec c) :
    Semi (fun x => (SG.group (P x) (b x)).index ≤ c x) := by
  let R (x : α) (z : ℕ × List (List ℕ)) :=
    (b x).factorial ≤ c x * z.1 ∧ Sample (P x) (b x) z.1 z.2
  have k : Semi (fun t : α × ℕ × List (List ℕ) => R t.1 t.2) :=
    (Semi.of_prim (nat_le.comp ((Lattice.fact_prim hb).comp fst)
      (nat_mul.comp (hc.comp fst) (fst.comp snd)))).and
      (sample_semi (ha.comp fst) (hp.comp fst) (hb.comp fst) (fst.comp snd) (snd.comp snd))
  exact (Semi.exists_of (R:=R) k).of_eq fun _ => (index_iff _ _ _).symm

theorem degree_prim (hb : Primrec b) : Primrec (fun x => Colours.degree (b x)) := by
  have v := Arithmetic.exp_prim.comp (Primrec.const 2) (nat_mul.comp hb hb)
  have u := nat_add.comp v v
  exact nat_mul.comp (nat_mul.comp (Primrec.const 32) u) u

end WilliamsSSE.Paper.Listing
end
