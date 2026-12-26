import Paper.ListingSelection

/-! # A total computable list with one representative per SSE class -/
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

open WilliamsSSE.Paper.Joint (Mark tagged Same)
open Actions (compose)

variable {L : List Ticket} {p q : Ticket}

open Partners
variable {X₀ Y₀ : Square} {F G : ℕ → Code} {u₀ : List Code} {t : Code}

variable {T₀ : α → List Code} {L₀ : α → List Ticket} {F₀ G₀ : α → ℕ → Code}

theorem supports_semi {p : α → Code} {u : α → Data}
    (hp : Primrec p) (hz : Primrec T₀) (hu : Primrec u) :
    Semi (fun x => Supports (p x) (T₀ x) (u x)) := by
  have hw := fst.comp hu
  have hn := fst.comp hw
  have hk := fst.comp (snd.comp hu)
  have hl := snd.comp (snd.comp hu)
  have h := Effective.code hw
  have ht := list_length.comp hz
  exact (semi_yes.comp (pair hp hw)).and ((semi_recurrent hn h).and
    ((roster_semi hn h hk hl).and
      ((included_semi hk ht (endpoints_prim hl) (table_prim hz)).and
       (included_semi ht hk (table_prim hz) (endpoints_prim hl)))))

theorem lists_semi : Semi (fun x : Code × List Code => Lists (decode x.1) x.2) := by
  have h : Semi (fun x : Code × List Code => Cert x.1 x.2) :=
    (clean_semi snd).and (Semi.exists_of (R := fun (t : Code × List Code) w => Supports t.1 t.2 w)
      (supports_semi (fst.comp fst) (snd.comp fst) snd))
  exact h.of_eq fun _ => cert_iff

theorem select [Inhabited β] {R : α → β → Prop}
    (s : Semi (fun x : α × β => R x.1 x.2)) (ex : ∀ a, ∃ b, R a b) :
    ∃ f : α → β, Computable f ∧ ∀ a, R a (f a) := by
  classical
  obtain ⟨V,hv,ev⟩ := s
  let read (n : ℕ) : β × ℕ := (Encodable.decode n).getD default
  have hr : Primrec read := option_getD.comp Primrec.decode (Primrec.const _)
  let works (a : α) (i : ℕ) := V ((a,(read i).1),(read i).2)
  have hw : PrimrecPred (fun x : α × ℕ => works x.1 x.2) :=
    hv.comp (pair (pair fst (fst.comp (hr.comp snd))) (snd.comp (hr.comp snd)))
  have ok (a : α) : ∃ n, works a n := by
    obtain ⟨b,e⟩ := ex a
    obtain ⟨t,v⟩ := (ev (a,b)).mp e
    exact ⟨Encodable.encode (b,t),by simpa [works,read] using v⟩
  have c : Computable (fun a => Nat.find (ok a)) :=
    Computable.find (P := works) hw.computablePred ok
  exact ⟨_,(fst.comp hr).to_comp.comp c,fun a => (ev (a,_)).mpr ⟨_,Nat.find_spec (ok a)⟩⟩

/-- The length counts the classes in the unrestricted shift-equivalence fibre.
The unique index condition specifies exactly which matrices they represent. -/
theorem representatives :
    ∃ f : Code → List Code, Computable f ∧ Computable (fun t => (f t).length) ∧
      ∀ t, (f t).length = Nat.card (Classes (decode t)) ∧ ∀ Y : Square,
        ShiftEquivalent (decode t) Y ↔ ∃! i : Fin (f t).length, SSE Y (decode (table (f t) i)) := by
  obtain ⟨f,c,h⟩ := select (R:=fun t v => Lists (decode t) v) lists_semi
    (fun t => exact_list (decode t))
  exact ⟨f,c,list_length.to_comp.comp c,fun t => ⟨(h t).length,(h t).unique⟩⟩

end WilliamsSSE.Paper.Listing
end
