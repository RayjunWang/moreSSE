import Paper.OrderCoordinates

/-! # Testing for bounded integral points in the trace kernel -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open Corner Module Matrix
variable {E F : Type} [Ring E] [Ring F] [Algebra ℚ E] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {z : E}
  {π : E →ₐ[ℚ] F} {h s n m r d B H : ℕ} {a : Central Λ z} {b : Central Ω (π z)}
  {o : Basis (Fin s) ℚ E} {c : Basis (Fin n) ℚ F} {I : Ideal E}

theorem box_iff (u : Forms.Integral Λ.toAddSubgroup o) (x : E) :
    vec o x ∈ (Forms.rows (Forms.entries B) s).map ratVec ↔ x ∈ Λ ∧ limited o B x := by
  rw [List.mem_map]
  constructor
  · rintro ⟨k,p,t⟩
    have h (i : Fin s) : o.repr x i = (k i:ℚ) := congrFun t.symm i
    refine ⟨Local.point u (fun i => ⟨k i,h i⟩),fun i => ?_⟩
    have q := (Forms.entries_mem _).mp ((Forms.rows_mem _ k).mp p i)
    rw [h]
    exact_mod_cast q
  rintro ⟨p,t⟩
  refine ⟨entry o x,(Forms.rows_mem ..).mpr ?_,funext (Corner.entry_eq u p)⟩
  intro i
  apply (Forms.entries_mem _).mpr
  have h := t i
  rw [← entry_eq u p i] at h
  exact_mod_cast h

theorem deviation_iff (u : Forms.Integral Λ.toAddSubgroup o) (x : E) :
    vec o x ∈ deviations B (lin o c π.toLinearMap) ↔
    π x=0 ∧ x ∈ Λ ∧ limited o B x := by
  have t : lin o c π.toLinearMap *ᵥ vec o x = 0 ↔ π x=0 := by
    rw [lin_vec,← vec_zero c,(vec_inj c).eq_iff]
    rfl
  rw [deviations,List.mem_filter,decide_eq_true_eq,t,box_iff u,and_comm]

end WilliamsSSE.Paper.OrderLocalization
end
