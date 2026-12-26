import Paper.NamedBlocks

/-! # Completeness of the finite code for a periodic bijection -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]

noncomputable def pack (w : Iso (wheel d A) (wheel d B)) : Block d A B :=
  (w.perm,w.perm.symm,w.displacement)

theorem valid_pack (w : Iso (wheel d A) (wheel d B)) : valid (pack w)=true :=
  (valid_iff _).mpr ⟨w.perm.symm_apply_apply,w.perm.apply_symm_apply⟩

theorem arranged (w : Iso (wheel d A) (wheel d B)) : applyBlock (pack w) (valid_pack w)=w := by
  suffices e : (applyBlock (pack w) (valid_pack w)).e=w.e by
    generalize applyBlock (pack w) (valid_pack w) = u at *
    cases u
    cases w
    congr
  apply Equiv.ext
  intro x
  let b := (wheel d A).origin x
  let j := (wheel d A).phase x
  have q : rotate b.val j=x := (wheel d A).decode x
  rw [← q,apply_move]
  change (wheel d B).move ((wheel d B).origin (w.e b.val)).val
      ((wheel d B).phase (w.e b.val)+j)=w.e ((wheel d A).move b.val j)
  rw [← Wheel.add,Wheel.decode,w.comm]

end WilliamsSSE.Paper.Named
end
