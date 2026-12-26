import Paper.CutData

/-! # The three tail equations and the change in the direct returns -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts
open Williams Williams.Action Williams.Subdivision Williams.Rounding
open Decoration Matrix PowerSeries Filter
variable {I J Λ : Type} [Fintype J]
  {u v a b n k : ℕ} {o : I → Λ} {c : Λ}
  {F G H : ℕ → Matrix (I ⊕ J) (I ⊕ J) ℕ}
  {U V W Z : Matrix I I S}
local notation "M" => Matrix I I ℕ
local notation "B" => Matrix (I ⊕ J) (I ⊕ J) ℕ
variable {A D P : Chart I J}

/-- The tail equalities start at two possibly distinct indices. -/
structure Tails (A : Chart I J) (u v : ℕ) : Prop where
  left : ∀ i ≥ u, A.enter (i+1) = A.enter i * A.graph
  right : ∀ j ≥ v, A.leave (j+1) = A.graph * A.leave j
  through : ∀ i ≥ u, ∀ j ≥ v, A.F (i+j+1) = A.enter i * A.leave j

theorem Tails.later (p : Tails A u v) (x : u ≤ a) (y : v ≤ b) : Tails A a b :=
  ⟨fun i h => p.left i (x.trans h),fun j h => p.right j (y.trans h),
    fun i h j g => p.through i (x.trans h) j (y.trans g)⟩

theorem Tails.turn (p : Tails A u v) : Tails A.turn v u := by
  refine ⟨fun i h => ?_,fun j h => ?_,fun i h j g => ?_⟩
  · simp only [Chart.turn,p.right i h,transpose_mul]
  · simp only [Chart.turn,p.left j h,transpose_mul]
  simp only [Chart.turn,Nat.add_comm i j,p.through j g i h,transpose_mul]

theorem fresh (p : Tails A u v) (n : ℕ) :
    direct A (u+1) v n = direct A u v n +
      if n=u+v+1 then A.enter u * A.leave v else 0 := by
  unfold direct
  split_ifs <;> first | omega | simp_all [p.through u le_rfl v le_rfl]

end WilliamsSSE.Paper.Cuts
end
