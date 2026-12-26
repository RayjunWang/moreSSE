import Paper.ListingUpper

/-! # Uniform certificates for changing to an enumerated diagonal block -/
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

abbrev Check := ∀ {m : ℕ}, Mat m m → ℕ → Prop

def Verifiable (F : Check) : Prop :=
  ∀ {α : Type} [Primcodable α] {a k : α → ℕ} {P : Family a a},
    Primrec a → Effective P → Primrec k → Semi (fun x => F (P x) (k x))

def AtBlock (F : Check) (A : Mat m m) (v : List ℕ) (i k : ℕ) : Prop :=
  ∃ u : Code, Enumerates m u.1 i v u.2 ∧ F (crop A u u) k

theorem block_iff (F : Check) (A : Mat m m) (v : List ℕ) (i k : ℕ) :
    AtBlock F A v i k ↔ ∃ n, ∃ e : Fin n ≃ Cell (labels m v) i,
      F ((block (labels m v) i i A).submatrix e e) k := by
  constructor
  · rintro ⟨u,t,f⟩
    obtain ⟨e,h⟩ := (enum_iff _ _ _ _ _).mp t
    rw [crop_eq (u:=u) (v:=u) (e:=e) (f:=e) h h] at f
    exact ⟨_,e,f⟩
  rintro ⟨n,e,h⟩
  refine ⟨tab e,(enum_iff _ _ _ _ _).mpr ⟨e,tab_eq e⟩,?_⟩
  rw [crop_eq (u:=tab e) (v:=tab e) (e:=e) (f:=e) (tab_eq e) (tab_eq e)]
  exact h

theorem block_semi {F : Check} (t : Verifiable F) (ha : Primrec a) (hp : Effective P)
    (hu : Primrec u) (hb : Primrec b) (hc : Primrec c) :
    Semi (fun x => AtBlock F (P x) (u x) (b x) (c x)) := by
  let R (x : α) (z : Code) := Enumerates (a x) z.1 (b x) (u x) z.2 ∧
    F (crop (P x) z z) (c x)
  have s : Primrec (Prod.fst : α × Code → α) := fst
  have g := enum_prim (ha.comp s) (fst.comp snd) (hb.comp s) (hu.comp s) (snd.comp snd)
  have d := crop_prim (ha.comp s) (ha.comp s) (hp.comp s) snd snd
  exact Semi.exists_of (R:=R) ((Semi.of_prim g).and (t (fst.comp snd) d (hc.comp fst)))

theorem rank_semi (ha : Primrec a) (hp : Effective P) (hc : Primrec c) :
    Semi (fun x => Joint.rank (P x) (Colours.degree (a x)) ≤ c x) := by
  have t := (Primrec.eq.comp ha (Primrec.const 1)).and (Effective.eq ha ha hp (.unit a))
  have s := (Semi.of_prim (t.and (nat_le.comp (Primrec.const 1) hc))).or
    ((Semi.of_prim t.not).and (index_semi ha hp (degree_prim ha) hc))
  refine s.of_eq fun x => ?_
  unfold Joint.rank
  split <;> simp_all only [false_and,true_and,or_false,false_or,not_true_eq_false,not_false_eq_true]

def Small (A : Mat m m) (k : ℕ) :=
  PrimitiveGraph A ∧ Joint.rank A (Colours.degree m) ≤ k

theorem small_semi : Verifiable Small := by
  intro α _ a c P ha hp hc
  exact (Signed.primitive_semi ha hp).and (rank_semi ha hp hc)

end WilliamsSSE.Paper.Listing
end
