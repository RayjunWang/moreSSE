import Paper.ThirdTerm

/-! # Finite lists of outputs and sums -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods.Arithmetic
open Williams.PositiveDelay Williams.StationaryTriangles WilliamsSSE.Signed
open Matrix Finset
variable {X I : Type} {Γ Δ Φ U V : Set (X → ℤ)} {a b c m n d : ℕ}
  {f g : X → ℤ}

theorem columns {F : I → Set (X → ℤ)} (h : ∀ i, Cost Γ a (F i)) (s : Finset I) :
    Cost Γ (s.card * a) (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,zero_mul]
    apply reuse
    simp
  | @insert i s b ih =>
    rw [card_insert_of_notMem b,Nat.add_mul,one_mul]
    apply (ih.together (h i)).out
    intro f hf
    obtain ⟨j,e⟩ := Set.mem_iUnion.mp hf
    obtain ⟨w,l⟩ := Set.mem_iUnion.mp e
    rcases Finset.mem_insert.mp w with rfl|g
    · exact Or.inr l
    exact Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨g,l⟩⟩)

theorem outputs {F : Fin n → Set (X → ℤ)} (h : ∀ i, Cost Γ a (F i)) :
    Cost Γ (n*a) (⋃ i, F i) := by
  simpa only [card_univ,Fintype.card_fin,mem_univ,Set.iUnion_true] using columns h univ

theorem sum_set (h : Constants Γ) {F : I → X → ℤ}
    (p : ∀ i, Term Γ a (F i)) (s : Finset I) :
    Term Γ (s.card*(a+1)) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,zero_mul,sum_empty]
    exact h.get 0
  | @insert i s b ih =>
    simp only [card_insert_of_notMem b,sum_insert b]
    rw [show (s.card+1)*(a+1) = a+s.card*(a+1)+1 by ring]
    exact (p i).add ih

theorem sum (h : Constants Γ) {F : Fin n → X → ℤ} (p : ∀ i, Term Γ a (F i)) :
    Term Γ (n*(a+1)) (fun x => ∑ i, F i x) := by
  simpa only [card_univ,Fintype.card_fin] using sum_set h p univ

end WilliamsSSE.Paper.LowPeriods.Arithmetic
end
