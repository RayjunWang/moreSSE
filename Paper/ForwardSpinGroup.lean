import Paper.ForwardRotations

/-! # Closure of the independent rotations and injectivity of the periodic character -/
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

theorem same_iso {r : ℕ} [NeZero r] {X : Type} {S : Wheel r X} {f g : Iso S S}
    (e : ∀ z, f.e z = g.e z) : f = g := by
  have t : f.e = g.e := Equiv.ext e
  cases f
  cases g
  congr

theorem spin_add (x y : SG.Vector N) (i : Fin N) :
    (spins x i).comp (spins y i) = spins (x+y) i := by
  apply same_iso
  intro z
  let S := W F i
  let f (x : SG.Vector N) (j : S.Base) := if j = chosenOrbit i then x i else 0
  have a (x : SG.Vector N) (z : Exact (i.val+1) F) :
      (spins x i).e z = S.move (S.origin z).val (f x (S.origin z) + S.phase z) := rfl
  change (spins y i).e ((spins x i).e z) = _
  rw [a,a,a,S.origin_move,S.phase_move,S.origin_base,S.phase_base,zero_add]
  unfold f
  simp only [Pi.add_apply]
  split <;> congr 1 <;> abel

theorem spin_zero (i : Fin N) : spins 0 i = Iso.id (W F i) := by
  apply same_iso
  intro z
  let S := W F i
  change S.move (S.origin z).val
    ((if S.origin z = chosenOrbit i then (0 : Fin (i.val+1)) else 0) + S.phase z) = z
  simp only [ite_self,zero_add,S.decode]

theorem spin_character (h : 0 < N) :
    Function.Injective (fun x : SG.Vector N => Obstruction.read h ((SG.plan N).value (spins x))) := by
  intro x y p
  simpa only [spin_value] using (Obstruction.read h).injective p

end WilliamsSSE.Paper.Forward
end
