import Paper.OrbitFrame

/-! # Period by period assembly of equivariant permutations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.PositiveDelay Bridge Phase
open Signed (Mat)
open Orbits Periods Equiv Finset
open scoped Fin.CommRing Fin.NatCast
variable {I : Type} [Fintype I] [DecidableEq I] {m N : ℕ}
  {A : Mat m m} {L : I → Z} {z : Z}

abbrev W (A : Mat m m) (i : Fin N) := wheel (i.val + 1) A

abbrev Self (N : ℕ) (A : Mat m m) := Plan.Match N A A

def unitMap (N : ℕ) (A : Mat m m) : Self N A := fun i => Iso.id (W A i)

def times (p q : Self N A) : Self N A := fun i => (p i).comp (q i)

def atPeriod (i : Fin N) (f : Iso (W A i) (W A i)) : Self N A :=
  Function.update (unitMap N A) i f

theorem at_main (i : Fin N) (f : Iso (W A i) (W A i)) : atPeriod i f i = f :=
  Function.update_self _ _ _

theorem at_other {i j : Fin N} (hn : j ≠ i) (f : Iso (W A i) (W A i)) :
    atPeriod i f j = Iso.id (W A j) := Function.update_of_ne hn _ _

theorem cost_at (i : Fin N) (f : Iso (W A i) (W A i)) :
    (SG.plan N).value (atPeriod i f) =
      f.cost (SG.rotation N (i.val+1)) (SG.sign N (i.val+1)) := by
  change (∑ j : Fin N, (atPeriod i f j).cost (SG.rotation N (j.val+1)) (SG.sign N (j.val+1))) = _
  rw [sum_eq_single i]
  · rw [at_main]
  · intro j _ hj
    rw [at_other hj,Iso.cost_id]
  · simp

theorem identity_at (i : Fin N) : atPeriod i (Iso.id (W A i)) = unitMap N A := by
  funext j
  by_cases h : j = i
  · subst j; exact at_main i _
  exact at_other h _

theorem comp_at (i : Fin N) (f g : Iso (W A i) (W A i)) :
    atPeriod i (f.comp g) = times (atPeriod i f) (atPeriod i g) := by
  funext j
  by_cases h : j = i
  · subst j; rw [times,at_main,at_main,at_main]
  rw [times,at_other h,at_other h,at_other h]
  exact iso_ext (fun _ => rfl)

theorem all_period_maps (P : Self N A → Prop) (unit : P (unitMap N A))
    (join : ∀ f g, P f → P g → P (times f g))
    (one : ∀ i (f : Iso (W A i) (W A i)), P (atPeriod i f)) (u : Self N A) : P u := by
  have all (s : Finset (Fin N)) : P fun i => if i ∈ s then u i else Iso.id (W A i) := by
    induction s using Finset.induction_on with
    | empty => simp only [notMem_empty,if_false]; exact unit
    | @insert j s hj ih =>
      let g : Self N A := fun i => if i ∈ s then u i else Iso.id (W A i)
      have h : (fun i => if i ∈ insert j s then u i else Iso.id (W A i)) =
          times g (atPeriod j (u j)) := by
        funext i
        by_cases e : i = j
        · subst i; simp only [times,g,mem_insert,true_or,if_true,hj,if_false,at_main]
          exact iso_ext (fun _ => rfl)
        simp only [times,g,mem_insert,e,false_or,at_other e]
        exact iso_ext (fun _ => rfl)
      rw [h]
      exact join _ _ ih (one j _)
  simpa only [mem_univ,if_true] using all univ

end WilliamsSSE.Paper.Decoration
end
