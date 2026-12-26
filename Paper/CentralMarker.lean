import Paper.CentralCompanion

/-! # A vertex occurring just once certifies the least period -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
open Periods

theorem marker [NeZero d] (h : 2 < d) (u : ℕ → Fin n)
    (m : ∀ i : ℕ, 0 < i → i < d → u i ≠ u 0)
    (s : ∀ i, i+1 < d → 0 < A (u i) (u (i+1)))
    (w : 0 < A (u (d-1)) (u 0)) : 0 < count d A := by
  let x : Signal d n := fun i => (u i.val,0)
  have p : Fits A x := by
    intro i
    change 0 < A (u i.val) (u (i+1:Fin d).val)
    have v : (1:Fin d).val=1 := by
      change 1%d=1
      exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add,v]
    by_cases j : i.val+1 < d
    · rw [Nat.mod_eq_of_lt j]
      exact s _ j
    rw [show i.val+1=d by omega,Nat.mod_self,show i.val=d-1 by omega]
    exact w
  have q : Full x := by
    intro t e
    have y := congrArg Prod.fst (e 0)
    rw [zero_add] at y
    by_contra a
    exact m t.val (Nat.pos_of_ne_zero (fun b => a (Fin.ext b))) t.isLt y
  exact Nat.card_pos_iff.mpr ⟨⟨⟨⟨x,p⟩,q⟩⟩,inferInstance⟩


end WilliamsSSE.Paper.Central
end

