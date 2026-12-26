import Paper.CentralLog

/-! # A free lattice of rank at most r cannot cover r+1 parity bits -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
variable {G L T : Type} [Group G] [AddCommGroup L] [AddCommGroup T]
  {f : G →* Multiplicative L} {χ : G →* Multiplicative T}

theorem rank_control [Module.Finite ℤ L] [Module.Free ℤ L]
    (p : Module.finrank ℤ L ≤ d)
    (u : L →+ (Fin (d+1) → Bit)) : ¬ Function.Surjective u := by
  intro sur
  let a := Module.finBasis ℤ L
  let v (x : Fin (Module.finrank ℤ L) → Bit) (i : Fin (d+1)) :=
    ∑ j, x j*u (a j) i
  have w : Function.Surjective v := by
    intro y
    obtain ⟨x,rfl⟩ := sur y
    refine ⟨fun i => (a.repr x i:Bit),?_⟩
    funext i
    have z := congrArg (fun t => u t i) (a.sum_repr x)
    simp only [map_sum,map_zsmul,Finset.sum_apply,zsmul_eq_mul] at z
    exact z
  have m := Fintype.card_le_of_surjective v w
  simp only [Fintype.card_fun,Fintype.card_fin] at m
  exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_of_le p))) m

theorem fewer [Module.Finite ℤ L] [Module.Free ℤ L]
    {ψ : G →* Multiplicative (Fin (d+1) → Bit)}
    (p : Module.finrank ℤ L ≤ d) (e : f.ker ≤ ψ.ker) :
    ¬ Function.Surjective ψ := by
  intro s
  exact rank_control ((lattice f).finrank_le.trans p) _ (lift_surjective e s)

end WilliamsSSE.Paper.Central
end
