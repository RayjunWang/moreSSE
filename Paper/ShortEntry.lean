import Paper.ShortOnto

/-!
# The marked companion entries returning to a base vertex
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay WilliamsSSE.Delay WilliamsSSE.Bridge
open Williams.Rounding.Hub Williams.Subdivision WilliamsSSE.Paper.Transport
variable {H : ℕ} {o : Fin l ≃ Site H (Fin n)} {P : Matrix (Fin n) (Fin n) Z}
  {D : Mat l l} {M : Type} [AddCommGroup M] [Module Z M] {u : Fin n → M}

namespace PrivateGraph

theorem base_entry (w : Companion o P D) (i : Fin l) (j : Fin n) (h : height (o i) ≤ 0) :
    D i (o.symm (site (.inl j : Vertex H P))) =
    count P (-height (o i)).toNat (o i).2 j := by
  let z : Site H (Fin n) := site (.inl j : Vertex H P)
  have y : height z = 0 := by simp [z,site,height,pos]
  have r : (D i (o.symm z) : ℤ) = -(Elementary.layer P ((-height (o i)).toNat+1)
      (o i).2 j) := by
    change ints D i (o.symm z) = _
    rw [show ints D = _ from w,submatrix_apply,Equiv.apply_symm_apply,companion_entry,
      if_neg (show height (o i) ≠ height z + 1 by omega),if_pos y,Matrix.zero_apply,
      zero_add,Delay.lane,if_pos h]
    rfl
  exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat r)

theorem base_cut (w : Companion o P D) (i : Fin l) (j : Fin n) (u : ℕ) :
    u < cut D (up o) 0 i (o.symm (site (.inl j : Vertex H P))) ↔
    Allowed (o i) (.inl j : Vertex H P) u := by
  rw [cut_lt,Allowed]
  unfold up
  by_cases h : height (o i) ≤ 0
  · rw [base_entry w i j h]
    omega
  omega

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
