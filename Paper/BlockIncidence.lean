import Paper.BilateralMotion

/-!
# Source and target incidence with arbitrary numbering of individual edges
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

def source (e : Fin n ≃ Arcs A) : Mat m n :=
  Matrix.of fun i j => mark (i = (e j).1)

def target (e : Fin n ≃ Arcs A) : Mat n m :=
  Matrix.of fun j i => mark ((e j).2.1 = i)

theorem original (e : Fin n ≃ Arcs A) : source e * target e = A := by
  ext i j
  rw [Matrix.mul_apply]
  change ∑ a, mark (i = (e a).1) * mark ((e a).2.1 = j) = _
  rw [Equiv.sum_comp e (fun a => mark (i = a.1) * mark (a.2.1 = j))]
  simp only [Arcs,Fintype.sum_sigma]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [mark]
    · intro b _ h
      simp [mark,h]
  · intro a _ h
    simp [mark,Ne.symm h]

theorem overlap (e : Fin n ≃ Arcs A) (i j : Fin n) :
    (target e * source e) i j = mark ((e i).2.1 = (e j).1) := by
  apply count_one _ (fun a => (e i).2.1 = a) (fun a => a = (e j).1)
  · exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,t⟩ => h.trans t⟩
  · exact fun _ _ h _ t _ => h.symm.trans t

theorem mark_pos {P : Prop} (h : 0 < mark P) : P := by
  by_contra k
  simp [mark,k] at h

theorem mark_thin (P : Prop) (i j : Fin (mark P)) : i = j := by
  have e := mark_pos (Nat.zero_lt_of_lt i.isLt)
  have h : mark P = 1 := if_pos e
  apply Fin.ext
  omega

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
