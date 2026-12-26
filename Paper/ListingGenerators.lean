import Paper.ListingDigits

/-! # Recognizing the two types of generators on finite arrays of natural numbers -/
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

def Turns (N i : ℕ) (v : List ℕ) :=
  ∃ j < i+1, SG.rotation N (i+1) (residue j i) = readVec N v

def Eligible (A : Mat m m) (N i : ℕ) (v : List ℕ) :=
  (1 ≤ Periods.count (i+1) A ∧ Turns N i v) ∨
    (i+2 ≤ Periods.count (i+1) A ∧ SG.sign N (i+1) = readVec N v)

theorem gen_iff (A : Mat m m) (N : ℕ) (v : List ℕ) :
    Generator A N (readVec N v) ↔ ∃ i < N, Eligible A N i v := by
  constructor
  · rintro ⟨i,⟨p,j,r⟩|e⟩
    · exact ⟨i,i.isLt,Or.inl ⟨p,j,j.isLt,by
        rw [show residue j.val i.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
        exact r⟩⟩
    exact ⟨i,i.isLt,Or.inr e⟩
  rintro ⟨i,h,⟨t,j,_,q⟩|u⟩
  · exact ⟨⟨i,h⟩,Or.inl ⟨t,residue j i,q⟩⟩
  exact ⟨⟨i,h⟩,Or.inr u⟩

theorem turns_prim (hb : Primrec b) (hc : Primrec c) (hu : Primrec u) :
    PrimrecPred (fun x => Turns (b x) (c x) (u x)) :=
  primEx (P:=fun x j =>
      SG.rotation (b x) (c x+1) (residue j (c x)) = readVec (b x) (u x))
    (succ.comp hc) (Numeric.equal (hb.comp fst) (.turn _ (hc.comp fst) snd)
      (.get _ (hu.comp fst)))

theorem eligible_prim (ha : Primrec a) (hp : Effective P)
    (hb : Primrec b) (hc : Primrec c) (hu : Primrec u) :
    PrimrecPred (fun x => Eligible (P x) (b x) (c x) (u x)) :=
  ((Periods.threshold_prim ha (Primrec.const 1) hc hp).and (turns_prim hb hc hu)).or
    ((Periods.threshold_prim ha (succ.comp (succ.comp hc)) hc hp).and
      (Numeric.equal hb (.swap _ hc) (.get _ hu)))

theorem gen_prim (ha : Primrec a) (hp : Effective P) (hb : Primrec b) (hu : Primrec u) :
    PrimrecPred (fun x => Generator (P x) (b x) (readVec (b x) (u x))) :=
  (primEx (P:=fun x i => Eligible (P x) (b x) i (u x)) hb
    (eligible_prim (ha.comp fst) (hp.comp fst) (hb.comp fst) snd (hu.comp fst))).of_eq
      fun _ => (gen_iff _ _ _).symm

end WilliamsSSE.Paper.Listing
end
