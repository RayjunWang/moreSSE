import Paper.NormalChoices

/-! # Span of a finite family after reducing its support -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ReductionLists
open Williams Williams.Marks Finset
variable {I M N : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M] [AddCommGroup N]
  {S : Finset I} {v w : I → M} {a b : ℕ}


omit [Fintype I] in
theorem combine (e : Walk ℤ S v w) (c : I → ℤ) :
    ∃ d : I → ℤ, ∑ i ∈ S, d i • w i = ∑ i ∈ S, c i • v i := by
  induction e generalizing c with
  | nil => exact ⟨_,rfl⟩
  | step v hi hj ij b => exact ⟨_,slide_sum hi hj ij c v b⟩
  | join _ _ f g =>
    obtain ⟨u,l⟩ := f c
    obtain ⟨t,p⟩ := g u
    exact ⟨t,p.trans l⟩

theorem shorten [Module.IsTorsionFree ℤ M] (h : Module.rank ℤ M ≤ a) (v : I → M) :
    ∃ (T : Finset I) (w : I → M), T.card ≤ a ∧
      ∀ i, ∃ c : T → ℤ, ∑ j : T, c j • w j = v i := by
  have u (i : I) : ∑ j ∈ (univ : Finset I), (if j = i then (1:ℤ) else 0) • v j = v i := by
    simp [ite_smul]
  by_cases l : a ≤ (univ : Finset I).card
  · obtain ⟨T,sub,n⟩ := exists_subset_card_eq l
    obtain ⟨w,e,p⟩ := compress (R := ℤ) h n.ge sub v
    refine ⟨T,w,n.le,?_⟩
    intro i
    obtain ⟨c,r⟩ := combine e (fun j => if j=i then 1 else 0)
    refine ⟨fun j => c j,?_⟩
    rw [sum_coe_sort T (fun j => c j • w j),← u i,← r]
    exact sum_subset sub (fun j hj hn => by rw [p _ hj hn,smul_zero])
  refine ⟨univ,v,le_of_not_ge l,?_⟩
  intro i
  refine ⟨fun j => if j.val = i then 1 else 0,?_⟩
  exact (sum_coe_sort univ (fun j => (if j = i then (1:ℤ) else 0) • v j)).trans (u i)

end WilliamsSSE.Paper.ReductionLists
end
