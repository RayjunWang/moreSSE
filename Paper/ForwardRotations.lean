import Paper.ForwardIndependence
import Paper.Binary

/-! # Independent rotations on a selected orbit of every length -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forward
open Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat Chain)
open Periods Orbits Stationary Decoration
variable {m n l N K : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l}
  {g : D A ≃ₗ[ℤ] D B} {f : D B ≃ₗ[ℤ] D C}
open Decoration.Binary
open scoped Fin.CommRing Classical

theorem available (i : Fin N) : Nonempty (W F i).Base := by
  have h := double_loop (A:=F) 0 (le_refl 2) (i.val+1) (Nat.succ_pos i.val)
  rw [count_orbits] at h
  exact Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right h)

def chosenOrbit (i : Fin N) := Classical.choice (available i)

def spins (x : SG.Vector N) : Self N F := fun i =>
  Iso.arrange (Equiv.refl _) (fun j => if j = chosenOrbit i then x i else 0)

theorem spin_value (x : SG.Vector N) : (SG.plan N).value (spins x) = x := by
  refine (Finset.sum_congr rfl ?_).trans (SG.resolve x)
  intro i _
  change (spins x i).cost (SG.rotation N (i.val+1)) (SG.sign N (i.val+1)) = _
  have e : sign (SG.sign N (i.val+1)) (Equiv.refl (W F i).Base) = 0 :=
    sign_ordered _ strictMono_id
  simp [spins,Iso.cost_arrange,e]

theorem spin_injective (N : ℕ) : Function.Injective (spins (N:=N)) :=
  Function.LeftInverse.injective (g:=(SG.plan N).value) spin_value

theorem spin_card (N : ℕ) : Nat.card (Set.range (spins (N:=N))) = N.factorial := by
  rw [Nat.card_range_of_injective (spin_injective N),Layers.vectors_card]

theorem forced_zero {x : SG.Vector N}
    (p : Induces (LinearEquiv.refl ℤ (D F)) (spins x)) : x = 0 := by
  obtain ⟨a,U,u,w,t,e⟩ := p
  erw [← spin_value x,← e]
  exact vector_unique (w.vector N t) (cost_identity F N)

end WilliamsSSE.Paper.Forward
end
