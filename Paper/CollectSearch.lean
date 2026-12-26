import Paper.CollectGenerate
import Paper.CollectEquality

/-! # Primitive recursive finite stages of the proof search -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Primrec

theorem combine_prim : Primrec₂ combine := by
  have a : Primrec fun p : Claim × Claim => p.1.1 := fst.comp fst
  have b : Primrec fun p : Claim × Claim => p.1.2 := snd.comp fst
  have c : Primrec fun p : Claim × Claim => p.2.1 := fst.comp snd
  have d : Primrec fun p : Claim × Claim => p.2.2 := snd.comp snd
  exact (list_cons.comp (b.pair a) (list_cons.comp
    ((list_append.comp a c).pair (list_append.comp b d))
    (list_cons.comp (guard_prim (Primrec.eq.comp b c) a d) (Primrec.const [])))).to₂

theorem close_prim : Primrec fun l : List Claim =>
    l.flatMap (fun x => l.flatMap (combine x)) := by
  have h : Primrec fun p : List Claim × Claim => p.1.flatMap (combine p.2) :=
    list_flatMap (g := fun p => combine p.2) fst
      (combine_prim.comp (snd.comp fst) snd).to₂
  exact list_flatMap (g := fun l x => l.flatMap (combine x)) Primrec.id h.to₂

theorem advance_prim {α : Type} [Primcodable α] {a n : α → ℕ} {f : α → List Claim}
    (ha : Primrec a) (hn : Primrec n) (hf : Primrec f) :
    Primrec fun z => advance (a z) (n z) (f z) :=
  list_append.comp (list_append.comp hf (initial_prim.comp ha (request_prim.comp hn)))
    (close_prim.comp hf)

theorem stage_prim : Primrec₂ stage := by
  change Primrec fun z : ℕ × ℕ => stage z.1 z.2
  refine (Primrec.nat_rec' (f := fun p : ℕ × ℕ => p.2)
    (h := fun z p => advance z.1 p.1 p.2) snd (Primrec.const ([] : List Claim))
    (advance_prim (fst.comp fst) (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
  intro p
  induction p.2 with
  | zero => rfl
  | succ n ih =>
    rw [stage]
    exact congrArg (advance p.1 n) ih

theorem membership_prim {α : Type} [Primcodable α] {n m : α → ℕ} {x y : α → Script}
    (hn : Primrec n) (hm : Primrec m) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun z => (x z, y z) ∈ stage (n z) (m z) := by
  exact (Primrec.eq.exists_mem_list.comp (stage_prim.comp hn hm)
    (hx.pair hy)).of_eq (by simp)

end WilliamsSSE.Paper.CentralWord
end
