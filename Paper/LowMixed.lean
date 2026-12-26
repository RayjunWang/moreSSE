import Paper.LowVertex

/-! # Order comparisons when exactly one vertex triple is constant -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}
open Williams.StationaryTriangles
variable {R R' : Rect m n} {S S' : Rect n m}
variable {i j u : Fin m} {k l t : Fin n}

theorem flat_source (i : Fin m) (d : k < l)
    (a : Letters P Q i i k) (b : Letters P Q i i l) (c : Letters P Q i i k) :
    move (arc P Q i i k a) (arc P Q i i l b) (arc P Q i i k c) =
      yes (LTpair a.1 c.1 a.2 c.2) := by
  simp only [move,first3,next3,tag,other,arc,token,Prod.Lex.toLex_lt_toLex,
    Prod.Lex.toLex_le_toLex,lt_self_iff_false,false_or,true_and,d,d.ne,d.not_gt,d.ne',
    false_and,true_or,and_true,and_false,yes_false,sub_zero,← Fin.lt_def,Fin.val_inj]

theorem skip_source (i : Fin m) (h : ¬Flat k l t) (d : ¬(k=t ∧ k < l))
    (a : Letters P Q i i k) (b : Letters P Q i i l) (c : Letters P Q i i t) :
    move (arc P Q i i k a) (arc P Q i i l b) (arc P Q i i t c) = 0 := by
  rw [move,back_test (not_flat (not_flat h)),back_test (not_flat h)]
  have u : first3 (arc P Q i i k a) (arc P Q i i l b) (arc P Q i i t c) →
      k ≤ l ∧ k ≤ t := by
    simp only [first3,tag,arc,token,Prod.Lex.toLex_lt_toLex,Prod.Lex.toLex_le_toLex,
      lt_self_iff_false,false_or,true_and]
    omega
  rw [yes_not (fun p => by have a₁ := u p.1;have a₂ := p.2;unfold Leads at a₂;omega),
    yes_not (fun p => by have a₁ := u p.1;have a₂ := p.2;unfold Leads at a₂;omega),sub_zero]

theorem flat_target (k : Fin n) (d : i < u)
    (a : Letters P Q i i k) (b : Letters P Q i u k) (c : Letters P Q u i k) :
    move (arc P Q i i k a) (arc P Q i u k b) (arc P Q u i k c) =
      yes (LEpair c.2 a.2 a.1 b.1) := by
  simp only [move,first3,next3,tag,other,arc,token,Prod.Lex.toLex_lt_toLex,
    Prod.Lex.toLex_le_toLex,lt_self_iff_false,false_or,true_and,d,d.ne,d.not_gt,d.ne',
    false_and,true_or,and_true,yes_false,sub_zero,← Fin.lt_def,← Fin.le_def,Fin.val_inj]

theorem other_target (k : Fin n) (h : ¬Flat i j u) (d : ¬(i=j ∧ i < u))
    (a : Letters P Q i j k) (b : Letters P Q j u k) (c : Letters P Q u i k) :
    move (arc P Q i j k a) (arc P Q j u k b) (arc P Q u i k c) =
      yes (i < j ∧ i < u) := by
  rw [move,front_test h]
  by_cases e : Leads i j u
  · obtain ⟨ij,iu⟩ : i < j ∧ i < u := by unfold Leads at e; omega
    simp only [next3,other,arc,token,Prod.Lex.toLex_lt_toLex,Prod.Lex.toLex_le_toLex,
      lt_self_iff_false,false_or,true_and,ij,iu,iu.ne',iu.not_gt,
      false_and,true_or,Leads,ij.le,yes_false,sub_zero]
  have a₁ : ¬(i < j ∧ i < u) := fun a => e ⟨a.1.le,a.2⟩
  simp [e,yes,a₁]

end WilliamsSSE.Paper.LowPeriods
end
