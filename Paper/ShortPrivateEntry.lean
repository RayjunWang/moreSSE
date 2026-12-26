import Paper.ShortEntry

/-!
# A private interior has its one incoming delay step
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

theorem adjacent (v : Interior H P) :
    height (site (prev v)) = height (site (.inr v)) + 1 ∧
    (site (prev v)).2 = (site (.inr v)).2 := by
  refine ⟨?_,(previous v).2⟩
  change -(pos (prev v) : ℤ) = -((v.2.val+1 : ℕ) : ℤ) + 1
  rw [(previous v).1]
  omega

theorem entry (w : Companion o P D) (i : Fin l) (v : Interior H P) :
    D i (o.symm (site (.inr v))) = if o i = site (prev v) then 1 else 0 := by
  have h : height (site (.inr v)) ≠ 0 := by
    change -((v.2.val+1 : ℕ) : ℤ) ≠ 0
    omega
  have f (t : Site H (Fin n)) :
      t = site (prev v) ↔ height t = height (site (.inr v)) + 1 ∧
        t.2 = (site (.inr v)).2 := by
    rw [← (adjacent v).1,← (adjacent v).2]
    exact Prod.ext_iff.trans (and_congr_left' Subtype.ext_iff)
  apply Nat.cast_injective (R := ℤ)
  change ints D i (o.symm (site (.inr v))) = _
  rw [show ints D = _ from w,submatrix_apply,Equiv.apply_symm_apply,companion_entry,
    if_neg h,Matrix.zero_apply,add_zero]
  by_cases e : height (o i) = height (site (.inr v)) + 1
  · simp [e,f,Matrix.one_apply]
  · simp [e,f]

theorem private_cut (w : Companion o P D) (i : Fin l) (v : Interior H P) (u : ℕ) :
    u < cut D (up o) 0 i (o.symm (site (.inr v))) ↔ Allowed (o i) (.inr v) u := by
  rw [cut_lt,entry w,Allowed]
  by_cases e : o i = site (prev v)
  · have t : up o i = 0 := by simp [up,e,site,height]
    simp [e,t]
  · simp [e]

theorem exact_cut (w : Companion o P D) (i : Fin l) (y : Vertex H P) (u : ℕ) :
    u < cut D (up o) 0 i (o.symm (site y)) ↔ Allowed (o i) y u := by
  cases y
  · exact base_cut w _ _ _
  · exact private_cut w _ _ _

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
