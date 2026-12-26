import Paper.ListingGenerators

/-! # Semidecision of subgroup membership under the actual encodings -/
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

theorem move_semi (ha : Primrec a) (hp : Effective P) (hb : Primrec b)
    (hu : Primrec u) (hv : Primrec v₀) :
    Semi (fun x => Move (P x) (b x) (u x) (v₀ x)) := by
  let R (x : α) (z : List ℕ) := Generator (P x) (b x) (readVec (b x) z) ∧
    readVec (b x) (u x) + readVec (b x) z = readVec (b x) (v₀ x)
  exact Semi.exists_of (R:=R) (Semi.of_prim
    ((gen_prim (ha.comp fst) (hp.comp fst) (hb.comp fst) snd).and
      (Numeric.equal (hb.comp fst) ((Numeric.get _ (hu.comp fst)).sum (.get _ snd))
        (.get _ (hv.comp fst)))))

theorem step_semi (ha : Primrec a) (hp : Effective P) (hb : Primrec b)
    (hu : Primrec u) (hv : Primrec v₀) :
    Semi (fun x => Step (P x) (b x) (u x) (v₀ x)) :=
  (Semi.of_prim (Numeric.equal hb (.get _ hu) (.get _ hv))).or
    ((move_semi ha hp hb hu hv).or (move_semi ha hp hb hv hu))

theorem member_semi (ha : Primrec a) (hp : Effective P) (hb : Primrec b) (hu : Primrec u) :
    Semi (fun x => readVec (b x) (u x) ∈ SG.group (P x) (b x)) := by
  have f : Primrec (fun t : (α × List ℕ) × List ℕ => t.1.1) := fst.comp fst
  exact (Semi.path (fun x => Step (P x) (b x)) (Primrec.const []) hu
    (step_semi (ha.comp f) (hp.comp f) (hb.comp f) (snd.comp fst) snd)).of_eq
      fun _ => (group_iff _ _ _).symm

end WilliamsSSE.Paper.Listing
end
