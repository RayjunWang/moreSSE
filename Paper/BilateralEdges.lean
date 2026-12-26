import Paper.BilateralMatrix

/-!
# The edge presentation of a matrix with arbitrary multiplicities
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {I J K : Type}

abbrev Arcs (A : Matrix I J ℕ) := Σ i, Σ j, Fin (A i j)

variable [Fintype I]

def edgeGraph (A : Matrix I I ℕ) : Graph where
  V := Arcs A
  edge e f := e.2.1 = f.1

theorem edge_step (A : Matrix I I ℕ) :
    Williams.Subdivision.SSE A (edgeGraph A).M := by
  let R := Matrix.of fun (i : I) (e : Arcs A) => mark (i = e.1)
  let S := Matrix.of fun (e : Arcs A) (j : I) => mark (e.2.1 = j)
  apply Williams.Subdivision.pair_of R S
  · ext i j
    simp only [Matrix.mul_apply, R, S, Matrix.of_apply, Arcs, Fintype.sum_sigma]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [mark]
      · intro b _ h
        simp [mark,h]
    · intro a _ h
      simp [mark,Ne.symm h]
  · ext e f
    apply count_one ((edgeGraph A).edge e f) (fun i => e.2.1 = i) (fun i => i = f.1)
    · constructor
      · exact fun p => ⟨f.1,p,rfl⟩
      · rintro ⟨i,rfl,r⟩
        exact r
    · exact fun _ _ u _ v _ => u.symm.trans v

end WilliamsSSE.Paper.Conjugacy
end
