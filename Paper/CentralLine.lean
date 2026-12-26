import Paper.CentralCompanion

/-! # The same eigenline over the integers of a field and over the residue fields -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
variable {g : Fin n → ℤ} {z : R}

theorem over_apply (X : ZMat n) (i j : Fin n) : over R X i j=(X i j:R) := rfl

theorem companion_step (g : Fin n → ℤ) (y : Fin n → R) (i : Fin n) (w : i.val+1 < n) :
    (over R (companion g) *ᵥ y) i=y ⟨i.val+1,w⟩ := by
  rw [mulVec,dotProduct,sum_eq_single ⟨i.val+1,w⟩]
  · simp [over_apply,companion,w]
  · intro j _ v
    have z : i.val+1≠j.val := fun h => v (Fin.ext h.symm)
    simp [over_apply,companion,w,z]
  simp

theorem acts (u : Relation g z) :
    over R (companion g) *ᵥ powerVec n z=z • powerVec n z := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases w : i.val+1<n
  · rw [companion_step _ _ _ w]
    exact pow_succ' z i.val
  have t : z*powerVec n z i=z^n := by rw [powerVec,← pow_succ',show i.val+1=n by omega]
  rw [t,u,mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  simp [over_apply,companion,w,powerVec]

theorem line (s : 0 < n) (g : Fin n → ℤ) (z : R) (y : Fin n → R)
    (t : over R (companion g)*ᵥy=z • y) :
    y=y ⟨0,s⟩ • powerVec n z := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,powerVec]
  obtain ⟨i,w⟩ := i
  induction i with
  | zero => simp
  | succ i ih =>
    have v : i < n := by omega
    have a := congrFun t ⟨i,v⟩
    rw [companion_step _ _ _ w,Pi.smul_apply,smul_eq_mul,ih v] at a
    rw [a]
    dsimp only
    rw [pow_succ']
    ring

end WilliamsSSE.Paper.Central
end
