import Paper.CollectCoefficient

/-! # Primitive recursive arithmetic on signed power lists -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Primrec

variable {α : Type} [Primcodable α]

theorem bounded {n : α → ℕ} (hn : Primrec n) (p : α → ℕ → Prop)
    (hp : PrimrecPred (fun z : α × ℕ => p z.1 z.2)) :
    PrimrecPred (fun x => ∀ i < n x, p x i) := by
  have g : PrimrecRel (fun i x => p x i) := hp.primrecRel.swap
  refine (g.forall_mem_list.comp (list_range.comp hn) Primrec.id).of_eq ?_
  intro a
  simp

theorem cross_prim : Primrec₂ cross := by
  have a : Primrec (fun p : (List ℕ × List ℕ) × ℕ =>
      p.1.2.map fun j => p.2+j) :=
    list_map (g := fun p j => p.2+j) (snd.comp fst) (nat_add.comp (snd.comp fst) snd).to₂
  exact (list_flatMap (g := fun (p : List ℕ × List ℕ) i => p.2.map fun j => i+j) fst a.to₂).to₂

theorem plus_prim : Primrec₂ plus :=
  (Primrec.pair (list_append.comp (fst.comp fst) (fst.comp snd))
    (list_append.comp (snd.comp fst) (snd.comp snd))).to₂

theorem minus_prim : Primrec minus := Primrec.pair snd fst

theorem times_prim : Primrec₂ times :=
  (Primrec.pair
    (list_append.comp (cross_prim.comp (fst.comp fst) (fst.comp snd))
      (cross_prim.comp (snd.comp fst) (snd.comp snd)))
    (list_append.comp (cross_prim.comp (fst.comp fst) (snd.comp snd))
      (cross_prim.comp (snd.comp fst) (fst.comp snd)))).to₂

theorem power_prim : Primrec power :=
  Primrec.pair (list_cons.comp Primrec.id (Primrec.const [])) (Primrec.const [])

theorem tally_prim : Primrec₂ tally :=
  (list_foldr (h := fun x : ℕ × List ℕ => fun p : ℕ × ℕ =>
    if p.1 = x.1 then p.2+1 else p.2) snd (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (fst.comp snd) (fst.comp fst))
      (nat_add.comp (snd.comp snd) (Primrec.const 1)) (snd.comp snd)).to₂).to₂

theorem same_prim {n : α → ℕ} {a b : α → Terms}
    (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred (fun x => same (n x) (a x) (b x)) := by
  apply bounded hn (fun x i => sameAt (a x) (b x) i)
  have pa := ha.comp (fst (β := ℕ))
  have pb := hb.comp (fst (β := ℕ))
  exact Primrec.eq.comp
    (nat_add.comp (tally_prim.comp snd (fst.comp pa)) (tally_prim.comp snd (snd.comp pb)))
    (nat_add.comp (tally_prim.comp snd (fst.comp pb)) (tally_prim.comp snd (snd.comp pa)))

end WilliamsSSE.Paper.CentralWord
end
