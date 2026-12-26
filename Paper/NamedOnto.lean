import Paper.NamedIntrinsic

/-! # Saturation with the obstruction in the orientation of the paper -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
variable {h : 0 < N}

theorem intrinsic_onto (h : 0 < N) (p : PrimitiveGraph A) (t : SG.Tail A N)
    (z : Obstruction.Values h A) :
    ∃ (n : ℕ) (B : Mat n n) (e : D B ≃ₗ[ℤ] D A), PrimitiveGraph B ∧
      ∃ r : Ordered e, Obstruction.omegaClass h (e:=e) r.1=z := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨v,rfl⟩ := (Obstruction.read h).surjective u
  obtain ⟨n,B,x,a,g⟩ := Saturation.saturated p t (-v)
  refine ⟨n,B,equiv (action x),a,ordered_equiv _,?_⟩
  let w := vector N (equiv_stationary (action x))
  have b : w - (-v) ∈ SG.group A N := by
    rw [← QuotientAddGroup.eq_zero_iff,QuotientAddGroup.mk_sub,← g]
    exact sub_eq_zero.mpr (vector_class N (action x))
  have j : -w-v ∈ SG.group A N := by
    rw [show -w-v = -(w - (-v)) by abel]
    exact (SG.group A N).neg_mem b
  have y := (Obstruction.read_mem h A _).mpr j
  rw [map_sub,← QuotientAddGroup.eq_zero_iff,QuotientAddGroup.mk_sub,sub_eq_zero] at y
  exact y

end WilliamsSSE.Paper.Named
end
