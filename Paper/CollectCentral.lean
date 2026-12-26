import Paper.CollectEvaluation

/-! # The projection test is primitive recursive at variable truncation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Primrec

theorem width_prim : Primrec width :=
  nat_add.comp (nat_max.comp fst (fst.comp snd)) (Primrec.const 1)

theorem extent_prim : Primrec extent :=
  list_foldr (h := fun _ p => max (width p.1) p.2) Primrec.id (Primrec.const 0)
    (nat_max.comp (width_prim.comp (fst.comp snd)) (snd.comp snd)).to₂

theorem get_prim : Primrec₂ get := list_getD nilTerms

theorem row_prim : Primrec₂ row := by
  have hi : Primrec fun p : Token × ArrayCode => p.1.1 := fst.comp fst
  have hj : Primrec fun p : Token × ArrayCode => p.1.2.1 := fst.comp (snd.comp fst)
  have ha : Primrec fun p : Token × ArrayCode => p.1.2.2 := snd.comp (snd.comp fst)
  have hd := times_prim.comp ha (get_prim.comp snd hj)
  exact (Primrec.ite (Primrec.eq.comp hi hj) snd
    (list_set.comp snd (hi.pair (plus_prim.comp hd (get_prim.comp snd hi))))).to₂

theorem action_prim : Primrec₂ action :=
  (list_foldr (h := fun _ p => row p.1 p.2) fst snd
    (row_prim.comp (fst.comp snd) (snd.comp snd)).to₂).to₂

theorem initialVec_prim : Primrec₂ initialVec :=
  (list_map (g := fun (p : ℕ × ℕ) i => if i = p.2 then power 0 else nilTerms)
    (list_range.comp fst) (Primrec.ite (Primrec.eq.comp snd (snd.comp fst))
      (Primrec.const (power 0)) (Primrec.const nilTerms)).to₂).to₂

theorem central_prim : PrimrecRel central := by
  have h : Primrec (fun p : ℕ × Script => extent p.2) := extent_prim.comp snd
  change PrimrecPred fun z : ℕ × Script => central z.1 z.2
  apply bounded h (fun p k => ∀ i < extent p.2, same p.1
    (get (action p.2 (initialVec (extent p.2) k)) i) (get (initialVec (extent p.2) k) i))
  have v : Primrec fun p : (ℕ × Script) × ℕ => initialVec (extent p.1.2) p.2 :=
    initialVec_prim.comp (h.comp fst) snd
  apply bounded (h.comp fst) (fun p i => same p.1.1
    (get (action p.1.2 (initialVec (extent p.1.2) p.2)) i)
      (get (initialVec (extent p.1.2) p.2) i))
  exact same_prim (fst.comp (fst.comp fst))
    (get_prim.comp ((action_prim.comp (snd.comp fst) v).comp fst) snd)
    (get_prim.comp (v.comp fst) snd)

end WilliamsSSE.Paper.CentralWord
end
