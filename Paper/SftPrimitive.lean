import Paper.SftGraph

/-!
# Primitive recursive block lists and overlap
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.SFT
open scoped Classical

open Primrec

theorem width_prim : Primrec width := by
  have h : Primrec (fun L : List ℕ => L.foldr (· + ·) 0) :=
    list_foldr (h := fun _ p => p.1+p.2) Primrec.id (Primrec.const 0)
      (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂
  have g : Primrec (List.sum : List ℕ → ℕ) := by
    refine h.of_eq ?_
    intro x
    induction x <;> simp_all
  exact g.comp (list_map (g := fun (_ : Presentation) x => x.length)
    snd (list_length.comp snd).to₂)

theorem words_prim : Primrec₂ words := by
  let r (z : (ℕ × ℕ) × ℕ × List (List ℕ)) := List.range z.1.1
  have e : Primrec r := list_range.comp (fst.comp fst)
  let l (z : ((ℕ × ℕ) × ℕ × List (List ℕ)) × ℕ) :=
    z.1.2.2.map (z.2 :: ·)
  have a : Primrec l :=
    list_map (snd.comp (snd.comp fst)) (list_cons.comp (snd.comp fst) snd).to₂
  change Primrec (fun x : ℕ × ℕ => words x.1 x.2)
  refine (Primrec.nat_rec' (h := fun z p => (List.range z.1).flatMap
    fun i => p.2.map (i :: ·)) snd (Primrec.const [[]]) (list_flatMap e a.to₂).to₂).of_eq ?_
  rintro ⟨a,n⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only at ih ⊢
    rw [words,← ih]

theorem catalogue_prim : Primrec catalogue :=
  words_prim.comp fst (succ.comp width_prim)

variable {α : Type} [Primcodable α] {p : α → Presentation} {u v : α → List ℕ}

theorem good_prim (hp : Primrec p) (hu : Primrec u) :
    PrimrecPred (fun x => ∀ w ∈ (p x).2, (u x).take w.length ≠ w) := by
  let f (x : α) (i : ℕ) := (p x).2.getD i []
  have hf : Primrec₂ f := ((list_getD []).comp ((snd.comp hp).comp fst) snd).to₂
  have hf' : Primrec (fun y : α × ℕ => f y.1 y.2) := hf.comp fst snd
  have z : PrimrecPred (fun y : α × ℕ => (u y.1).take (f y.1 y.2).length ≠ f y.1 y.2) :=
    (Primrec.eq.comp (list_take.comp (list_length.comp hf') (hu.comp fst))
      hf').not
  refine (primAll (P := fun x i => (u x).take (f x i).length ≠ f x i)
    (list_length.comp (snd.comp hp)) z).of_eq ?_
  intro x
  simp only [f,List.getD_eq_getElem?_getD]
  constructor
  · intro h w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
    simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using h i hi
  · intro h i hi
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact h _ (List.getElem_mem hi)

theorem overlap_prim (hp : Primrec p) (hu : Primrec u) (hv : Primrec v) :
    PrimrecPred (fun x => overlap (p x) (u x) (v x)) :=
  (Primrec.eq.comp (list_tail.comp hu) (list_take.comp (width_prim.comp hp) hv)).and
    (good_prim hp hu)

end WilliamsSSE.Paper.Conjugacy.SFT
end
