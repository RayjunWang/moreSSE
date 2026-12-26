import Paper.Bilateral

/-!
# The zero-one matrix of a one-step alphabet
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

def mark (P : Prop) : ℕ := if P then 1 else 0

def Graph.M (G : Graph) : Matrix G.V G.V ℕ :=
  Matrix.of fun i j => mark (G.edge i j)

theorem count_one {I : Type} [Fintype I] (P : Prop) (f g : I → Prop)
    (exists_iff : P ↔ ∃ i, f i ∧ g i)
    (unique : ∀ i j, f i → g i → f j → g j → i = j) :
    (∑ i, mark (f i) * mark (g i)) = mark P := by
  by_cases h : P
  · obtain ⟨i, hi, gi⟩ := exists_iff.mp h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [mark,if_pos h,if_pos hi,if_pos gi,mul_one]
    · intro j _ hj
      by_cases u : f j
      · have v : ¬g j := fun e => hj (unique j i u e hi gi)
        simp [mark,v]
      · simp [mark,u]
  · rw [show mark P = 0 from if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases a : f i
    · have b : ¬g i := fun u => h (exists_iff.mpr ⟨i,a,u⟩)
      simp [mark,b]
    · simp [mark,a]

theorem relabel (e : G.V ≃ H.V)
    (h : ∀ x y, G.edge x y ↔ H.edge (e x) (e y)) :
    Williams.Subdivision.SSE G.M H.M := by
  let R := Matrix.of fun (x : G.V) (y : H.V) => mark (e x = y)
  let S := Matrix.of fun (y : H.V) (x : G.V) => mark (H.edge y (e x))
  apply Williams.Subdivision.pair_of R S
  · ext i j
    apply count_one (G.edge i j) (fun k => e i = k) (fun k => H.edge k (e j))
    · constructor
      · exact fun r => ⟨e i,rfl,(h i j).mp r⟩
      · rintro ⟨k,rfl,u⟩
        exact (h i j).mpr u
    · exact fun _ _ r _ s _ => r.symm.trans s
  · ext i j
    apply count_one (H.edge i j) (fun k => H.edge i (e k)) (fun k => e k = j)
    · constructor
      · intro q
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        rwa [Equiv.apply_symm_apply]
      · rintro ⟨k,u,rfl⟩
        exact u
    · exact fun _ _ _ r _ s => e.injective (r.trans s.symm)

end WilliamsSSE.Paper.Conjugacy
end
