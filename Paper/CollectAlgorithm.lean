import Paper.CollectHalt

/-! # A total computable function on the truncation and the input word -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Primrec

open scoped Classical

theorem guess_prim : Primrec guess :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const ([],0))

theorem good_prim : PrimrecPred good :=
  (nat_lt.comp (Primrec.const 0) fst).and (central_prim.comp fst snd)

theorem evidence_prim : PrimrecRel evidence := by
  have x : Primrec fun p : Problem × ℕ => p.1.1 := fst.comp fst
  have g : Primrec fun p : Problem × ℕ => guess p.2 := guess_prim.comp snd
  exact (membership_prim x (snd.comp g) (relative_prim.comp (snd.comp fst))
    (rep_prim.comp x (fst.comp g))).primrecRel

theorem ready_prim : PrimrecPred fun p : Problem × ℕ => ready p.1 p.2 :=
  (good_prim.not.comp fst).or (evidence_prim.comp fst snd)

theorem index_computable : Computable index :=
  Computable.find (P := ready) ready_prim.computablePred halts

theorem answer_prim : Primrec₂ answer :=
  (Primrec.ite (good_prim.comp fst)
    (option_some.comp (normalize_prim.comp (fst.comp fst) (fst.comp (guess_prim.comp snd))))
    (Primrec.const none)).to₂

theorem solver_computable : Computable solver :=
  (answer_prim.comp Primrec.fst Primrec.snd).to_comp.comp (Computable.id.pair index_computable)

end WilliamsSSE.Paper.CentralWord
end
