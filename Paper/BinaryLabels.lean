import Paper.Binary

/-! # Bit complementation as a labelled identity step -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration.Binary
open Williams Williams.PositiveDelay Matrix Stationary Periods Orbits
open WilliamsSSE.Signed (Mat)
open scoped Fin.CommRing Fin.NatCast
variable {d : ℕ} [NeZero d]

def inputLabels : Packing F 1 F := fun i j =>
  Equiv.ofBijective (fun x => ⟨i,⟨0,by simp⟩,x⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun x y e => ?_,by
      simp only [Parts,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
      simp [Matrix.one_apply]
      intro h
      exact (h (Subsingleton.elim _ _)).elim⟩
    exact Fin.ext (congrArg (fun z : Parts (1 : Mat 1 1) F i j => z.2.2.val) e))

def outputLabels : Packing F F 1 := fun i j =>
  Equiv.ofBijective (fun x => ⟨j,x.rev,⟨0,by simp⟩⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun x y e => ?_,by
      simp only [Parts,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
      simp [Matrix.one_apply]
      intro h
      exact (h (Subsingleton.elim _ _)).elim⟩
    have q : x.rev=y.rev := Fin.ext
      (congrArg (fun z : Parts F (1 : Mat 1 1) i j => z.2.1.val) e)
    simpa using congrArg Fin.rev q)

def complement : Moves F F := change inputLabels outputLabels

theorem labelled : Raw F F 1 complement := .step _ _

theorem identity_action :
    Models (LinearMap.id : D F →ₗ[ℤ] D F) 1 0 := by
  simpa only [pow_zero] using Models.id F 0

theorem flips (x : Point d F) (i : Fin d) :
    (((complement d).functor x).val i).2 + (x.val i).2 = 1 := by
  have h := congrArg (fun v => (v i).a) (inputLabels.pivot_read outputLabels x)
  let y := (complement d).functor x
  change 2-((y.val i).2+1)=(x.val i).2 at h
  have p : (y.val i).2 < 2 := y.property i
  change (y.val i).2 + (x.val i).2 = 1
  omega

end WilliamsSSE.Paper.Decoration.Binary
end
