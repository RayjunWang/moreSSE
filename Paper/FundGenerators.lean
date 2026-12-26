import Paper.Funded

/-! # The individual rotation and swap have the required prices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.PositiveDelay Bridge Phase
open Signed (Mat)
open Orbits Periods Equiv Finset
open scoped Fin.CommRing Fin.NatCast
variable {I : Type} [Fintype I] [DecidableEq I] {m N : ℕ}
  {A : Mat m m} {L : I → Z} {z : Z}
open Detection
variable {δ ε : I → ℕ} {σ τ : Perm I} {u v : Self N A}

namespace Tags
variable (a : Tags N A L)

omit [Fintype I] [DecidableEq I] in
theorem framed_description (i : Fin N) (π : Perm (W A i).Base)
    (s : (W A i).Base → Fin (i.val+1))
    (here : ∀ x, σ.symm (a.mark i x) = a.mark i (π x) ∧
      (δ (a.mark i x) : Fin (i.val+1)) = -s x)
    (there : ∀ j, j ≠ i → ∀ x, σ.symm (a.mark j x) = a.mark j x ∧ δ (a.mark j x) = 0) :
    a.Describes δ σ (atPeriod i (framed (a.point i) π s)) := by
  intro j t
  by_cases h : j = i
  · subst j
    rw [at_main,framed_perm,framed_eval _ (a.origin i),(here t).2,(W A i).add,
      add_neg_cancel,(W A i).start]
    exact ⟨(here t).1,rfl⟩
  rw [at_other h,(there j h t).2,Nat.cast_zero,(W A j).start]
  have e : (Iso.id (W A j)).perm t = t := (W A j).origin_base t
  rw [e]
  exact ⟨(there j h t).1,rfl⟩

theorem fund_swap (c : ∀ b, (fullList L z b).coeff 0 = 0)
    (i : Fin N) (x y : (W A i).Base) (h : x ≠ y) :
    a.Funded z (atPeriod i (framed (a.point i) (swap x y) 0)) := by
  refine ⟨fun _ => 0,swap (a.mark i x) (a.mark i y),?_,a.framed_description _ _ _ ?_ ?_⟩
  · erw [cost_at,framed_cost,swap_price _ (SG.twice _ _) h]
    have e := eq_neg_of_add_eq_zero_left (SG.twice N (i.val+1))
    simp only [Pi.zero_apply,sum_const_zero,map_zero,zero_add,← e]
    exact book_swap c i.isLt (a.power i x) (a.power i y) ((a.inj i).ne h)
  · intro t
    simp only [symm_swap,Pi.zero_apply,Nat.cast_zero,neg_zero,and_true]
    by_cases b : t = x
    · subst t; simp
    by_cases d : t = y
    · subst t; simp
    rw [swap_apply_of_ne_of_ne ((a.inj i).ne b) ((a.inj i).ne d),swap_apply_of_ne_of_ne b d]
  intro j hj t
  rw [symm_swap,swap_apply_of_ne_of_ne (a.disjoint hj _ _) (a.disjoint hj _ _)]
  exact ⟨rfl,rfl⟩

theorem fund_spin (c : ∀ b, (fullList L z b).coeff 0 = 0) (spare : ∃ b, L b = 0)
    (i : Fin N) (x : (W A i).Base) (y : Fin (i.val+1)) :
    a.Funded z (atPeriod i (framed (a.point i) 1 (fun t => if t = x then y else 0))) := by
  obtain ⟨b,sb⟩ := spare
  refine ⟨Phase.spin (a.mark i x) (-y).val,1,?_,a.framed_description _ _ _ ?_ ?_⟩
  · erw [cost_at,framed_cost]
    have e : Orbits.sign (SG.sign N (i.val+1)) (1 : Perm (W A i).Base) = 0 :=
      sign_ordered _ strictMono_id
    simp only [e,add_zero,sum_ite_eq',mem_univ,if_true,← map_neg]
    exact book_spin c i.isLt (a.power i x) sb (-y)
  · intro t
    refine ⟨rfl,?_⟩
    by_cases h : t = x
    · subst t; simp [Phase.spin]
    simp [Phase.spin,(a.inj i).ne h,h]
  intro j hj t
  exact ⟨rfl,if_neg (a.disjoint hj t x)⟩

theorem fund (c : ∀ b, (fullList L z b).coeff 0 = 0) (spare : ∃ b, L b = 0)
    (p : Self N A) : a.Funded z p := by
  have h := based_list c
  rw [diag_identity] at h
  apply all_period_maps _ (a.unit h) (fun _ _ => a.join h) _ p
  intro i f
  apply generates (a.point i) (a.origin i) (fun f => a.Funded z (atPeriod i f)) _
    _ (a.fund_swap c i) (a.fund_spin c spare i) f
  · rw [identity_at]; exact a.unit h
  intro f g p q
  rw [comp_at]
  exact a.join h p q

end Tags

end WilliamsSSE.Paper.Decoration
end
