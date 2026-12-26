import Paper.ParallelTriple

/-! # Primitive presentations with Perron value greater than one -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Parallel
open Williams Williams.Components WilliamsSSE.Marker Matrix
open Classical
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ}
  {x y : I} {k n p : ℕ}

theorem growth {r : ℝ} {v : I → ℝ} (h : PrimitiveGraph A) (f : Perron.Eigen A r v) :
    Marker.Full A := by
  obtain ⟨e,p,hp,s⟩ := h
  cases subsingleton_or_nontrivial I with
  | inl h =>
    refine ⟨1,by decide,fun i j => ?_⟩
    rw [pow_one,Subsingleton.elim j i]
    have u := congrFun f.eq i
    change (∑ k, Perron.realM A i k * v k) = r * v i at u
    rw [Finset.sum_eq_single i] at u
    · have b : (A i i : ℝ) = r := mul_right_cancel₀ (f.pos i).ne' u
      have y : (1 : ℝ) < A i i := f.larger.trans_eq b.symm
      exact_mod_cast y
    · exact fun k _ n => (n (Subsingleton.elim _ _)).elim
    simp
  | inr h =>
    refine ⟨p+p,by omega,fun i j => ?_⟩
    rw [pow_add,Matrix.mul_apply]
    have b : ∑ _ : I, (1 : ℕ) ≤ ∑ k, (A^p) i k * (A^p) k j :=
      Finset.sum_le_sum fun k _ => Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (s i k) (s k j))
    refine le_trans ?_ b
    have z : 1 < Fintype.card I := Fintype.one_lt_card
    simpa using (show 2 ≤ Fintype.card I from z)

/-- The graph of the new presentation is primitive and contains at least
three distinct edges with the same initial and terminal vertices. -/
theorem parallel {r : ℝ} {v : I → ℝ} (h : PrimitiveGraph A) (f : Perron.Eigen A r v) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (B : Matrix J J ℕ)
      (P : Matrix I J ℕ) (u v : J), Action.Word A B P ∧ PrimitiveGraph B ∧ 3 ≤ B u v := by
  let _ := h.1
  obtain ⟨J,s,d,B,P,u,v,w,⟨p,hp,b⟩,t⟩ := triple (growth h f)
  exact ⟨J,s,d,B,P,u,v,w,⟨⟨u⟩,p,hp,b.nz⟩,t⟩

end WilliamsSSE.Paper.Parallel
end
